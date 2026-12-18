import RaizForest

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {γ : Type*} [DecidableEq γ] {a : β → γ} {s : β → Bool} {v w : γ}
variable {x y : β} {e : α} {b : γ → Bool}


/-- All nonsingletons have to split. -/
def SplitAll (E : α → Finset β) (P : Finset α) (a : β → γ)
    (s : β → Bool) (b : γ → Bool) : Prop :=
  ∀ e ∈ P, (∃ x ∈ E e, b (a x) = s x) ∧
    (2 ≤ (E e).card → ∃ x ∈ E e, b (a x) ≠ s x)

def PairRows (E : α → Finset β) (P : Finset α) : Prop :=
  ∀ e ∈ P, (E e).card = 2

def Forest (E : α → Finset β) (P : Finset α) (a : β → γ) : Prop :=
  ∀ Q ⊆ P, Q.Nonempty → PairRows E Q → Q.card < ((Q.biUnion E).image a).card

omit [DecidableEq α] in
theorem Forest.distinct (h : Forest E P a) (i : e ∈ P) (u : E e = {x,y}) (d : x ≠ y) :
    a x ≠ a y := by
  intro w
  have z : PairRows E {e} := fun f j => by rw [mem_singleton.mp j,u,card_pair d]
  have k := h {e} (singleton_subset_iff.mpr i) (singleton_nonempty _) z
  simp [u,w] at k

theorem Forest.reduce (h : Forest E P a) (i : e ∈ P) (u : E e = {x,y}) (d : x ≠ y) :
    Forest E (P.erase e) (fun z => if a z = a x then a y else a z) := by
  intro Q j t q
  have r : e ∉ Q := fun g => (mem_erase.mp (j g)).1 rfl
  have l : PairRows E (insert e Q) := by
    intro f w
    rcases mem_insert.mp w with rfl|b'
    · rw [u,card_pair d]
    exact q _ b'
  have k := h (insert e Q) (insert_subset i (j.trans (erase_subset _ _)))
    (insert_nonempty _ _) l
  let f (z : β) := if a z = a x then a y else a z
  have sub : ((insert e Q).biUnion E).image a ⊆ insert (a x)
      (insert (a y) ((Q.biUnion E).image f)) := by
    intro b' b''
    obtain ⟨z,g,rfl⟩ := mem_image.mp b''
    obtain ⟨w,m,o⟩ := mem_biUnion.mp g
    rcases mem_insert.mp m with rfl|p
    · rw [u] at o
      rcases mem_insert.mp o with rfl|p
      · exact mem_insert_self _ _
      rw [mem_singleton.mp p]
      exact mem_insert_of_mem (mem_insert_self _ _)
    by_cases v : a z = a x
    · exact mem_insert.mpr (.inl v)
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr
      ⟨_,mem_biUnion.mpr ⟨_,p,o⟩,if_neg v⟩))
  have b' := card_le_card sub
  have z := card_insert_le (a x) (insert (a y) ((Q.biUnion E).image f))
  have v := card_insert_le (a y) ((Q.biUnion E).image f)
  rw [card_insert_of_notMem r] at k
  change _ < ((Q.biUnion E).image f).card
  by_cases used : a y ∈ (Q.biUnion E).image f
  · rw [insert_eq_of_mem used] at z b'
    omega
  have n : (Q.biUnion E).image a ⊆ (Q.biUnion E).image f := by
    intro w m
    obtain ⟨u,i',rfl⟩ := mem_image.mp m
    by_cases c : a u = a x
    · exact (used (mem_image.mpr ⟨_,i',if_pos c⟩)).elim
    exact mem_image.mpr ⟨_,i',if_neg c⟩
  exact lt_of_lt_of_le (h _ (j.trans (erase_subset _ _)) t q) (card_le_card n)

end Sauer.Roots
