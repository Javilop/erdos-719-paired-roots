import RaizArity

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {γ : Type*} [DecidableEq γ] {a : β → γ} {s : β → Bool} {v w : γ}

/-- The active blocks are disjoint, and at most one is allowed to be a
singleton. A singleton prescribes a literal on a specified side. -/
structure Groups (E : α → Finset β) (P : Finset α) : Prop where
  separate : Match E P
  live : Live E P
  single : ∀ i ∈ P, ∀ j ∈ P, (E i).card < 2 → (E j).card < 2 → i = j

omit [DecidableEq α] [DecidableEq β] in
theorem Groups.sub (h : Groups E P) (i : Q ⊆ P) : Groups E Q :=
  ⟨h.separate.sub i,fun e j => h.live e (i j),
    fun e j g k => h.single e (i j) g (i k)⟩

omit [DecidableEq α] in
theorem Groups.size (h : Groups E P) : P.card * 2 ≤ (P.biUnion E).card + 1 := by
  classical
  have dis : (P : Set α).PairwiseDisjoint E := by
    intro i u j v d
    exact disjoint_left.mpr fun x a b => d (h.separate _ u _ v _ a b)
  rw [card_biUnion dis]
  let R := P.filter fun i => (E i).card < 2
  have one : R.card ≤ 1 := by
    exact card_le_one.mpr fun i a j b => h.single i (mem_filter.mp a).1 j
      (mem_filter.mp b).1 (mem_filter.mp a).2 (mem_filter.mp b).2
  have hh : (∑ _i ∈ P, 2) ≤ ∑ i ∈ P, ((E i).card + if (E i).card < 2 then 1 else 0) := by
    refine sum_le_sum fun i j => ?_
    have := card_pos.mpr (h.live _ j)
    split <;> omega
  rw [sum_add_distrib, ← sum_filter] at hh
  simp only [sum_const, smul_eq_mul, mul_one] at hh
  exact hh.trans (Nat.add_le_add_left one _)

omit [DecidableEq α] in
theorem Groups.choose (h : Groups E P) (b : Twice (P.biUnion E) a) :
    ∃ r : ↥P → β, (∀ i, r i ∈ E i.val) ∧ Function.Injective (fun i => a (r i)) := by
  classical
  have bound (Q) (i : Q ⊆ P) : Q.card ≤ (Q.biUnion (fun e => (E e).image a)).card := by
    have sub : Q.biUnion E ⊆ P.biUnion E := by
      intro x j
      obtain ⟨e,g,z⟩ := mem_biUnion.mp j
      exact mem_biUnion.mpr ⟨e,i g,z⟩
    have k : (Q.biUnion E).image a ⊆ Q.biUnion (fun e => (E e).image a) := by
      intro x j
      obtain ⟨y,u,rfl⟩ := mem_image.mp j
      obtain ⟨e,g,z⟩ := mem_biUnion.mp u
      exact mem_biUnion.mpr ⟨e,g,mem_image_of_mem a z⟩
    have d := card_le_card k
    have l := (h.sub i).size
    have c := (b.sub sub).count
    omega
  obtain ⟨f,inj,hit⟩ := representatives P _ bound
  have choose (i : ↥P) := mem_image.mp (hit i)
  choose r j v using choose
  exact ⟨r,j, fun i k d => inj ((v i).symm.trans (d.trans (v k)))⟩

end Sauer.Roots
