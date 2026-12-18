import RaizHall

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {γ : Type*} [DecidableEq γ] {a : β → γ} {s : β → Bool} {v w : γ}

/-- Each variable occurs at most twice in the pool of active literals. -/
def Twice (U : Finset β) (a : β → γ) : Prop :=
  ∀ v, (U.filter fun x => a x = v).card ≤ 2

omit [DecidableEq β] in
theorem Twice.sub (h : Twice U a) (i : V ⊆ U) : Twice V a :=
  fun v => (card_le_card (filter_subset_filter _ i)).trans (h v)

omit [DecidableEq β] in
theorem Twice.count (h : Twice U a) : U.card ≤ (U.image a).card * 2 := by
  have b := sum_card_fiberwise_eq_card_filter U (U.image a) a
  rw [filter_eq_self.mpr (fun x i => mem_image_of_mem a i)] at b
  rw [← b]
  exact (sum_le_sum (fun v _ => h v)).trans (le_of_eq (by simp))

omit [DecidableEq β] in
theorem Twice.pick (h : Twice U a) (z : 3 ≤ U.card) :
    ∃ x ∈ U, ∃ y ∈ U, a x ≠ a y := by
  by_contra n
  have b : (U.image a).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro u i v j
    obtain ⟨x,g,rfl⟩ := mem_image.mp i
    obtain ⟨y,e,rfl⟩ := mem_image.mp j
    exact of_not_not fun d => n ⟨x,g,y,e,d⟩
  have := h.count
  omega

variable {x y : β}

theorem Twice.spare (h : Twice U a) (i : V ⊆ U) (xU : x ∈ U) (xV : x ∉ V) :
    (V.filter fun z => a z = a x).card ≤ 1 := by
  have b : (V.filter fun z => a z = a x) ⊆ (U.filter fun z => a z = a x).erase x := by
    intro z j
    obtain ⟨k,t⟩ := mem_filter.mp j
    exact mem_erase.mpr ⟨fun g => xV (g ▸ k),mem_filter.mpr ⟨i k,t⟩⟩
  have r := card_le_card b
  rw [card_erase_of_mem (show x ∈ U.filter fun z => a z = a x from mem_filter.mpr ⟨xU,rfl⟩)] at r
  have := h (a x)
  omega

/-- Identify two components and forget the triple just used.
Each former component now contributes at most one spare occurrence. -/
theorem Twice.fuse (h : Twice U a) (i : V ⊆ U) (xU : x ∈ U) (xV : x ∉ V)
    (yU : y ∈ U) (yV : y ∉ V) :
    Twice V (fun z => if a z = a x then a y else a z) := by
  intro v
  by_cases k : v = a y
  · subst v
    have r := h.spare i xU xV
    have t := h.spare i yU yV
    refine le_trans (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add r t))
    intro z j
    obtain ⟨g,b⟩ := mem_filter.mp j
    dsimp only at b
    split at b
    · exact mem_union_left _ (mem_filter.mpr ⟨g,by assumption⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨g,b⟩)
  refine (card_le_card ?_).trans (h v)
  intro z j
  obtain ⟨g,b⟩ := mem_filter.mp j
  dsimp only at b
  split at b
  · exact (k b.symm).elim
  exact mem_filter.mpr ⟨i g,b⟩

end Sauer.Roots
