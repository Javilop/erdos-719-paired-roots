import RaizCycles
import RaizBlocks

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {B I J X Y Z L : Finset β} {x y z u v : β} {e : α}

/-- Z contains all branch vertices on odd cycles in the high subgraph. -/
structure Branches (E : α → Finset β) (G : Finset α) (D Z : Finset β) : Prop where
  inside : Z ⊆ D
  high : ∀ x ∈ D, 3 ≤ (near E G x).card
  bound : ∀ C ⊆ D, OddCycle E G C → ∀ x ∈ C, x ∉ Z →
    (near E G x ∩ D).card ≤ 2

def Sparse (E : α → Finset β) (G : Finset α) (Z : Finset β) : Prop :=
  ∀ x ∈ Z, ∀ y ∈ Z, y ∉ near E G x

theorem small_sparse (h : Z.card ≤ 1) : Sparse E G Z := by
  intro x i y j g
  exact (mem_near.mp g).1 (card_le_one_iff.mp h j i)

/-- Both directions through a non-branch point are forced. -/
theorem Branches.through (a : Branches E G D Z) (k : C ⊆ D) (c : OddCycle E G C)
    (j : x ∈ C) (o : x ∉ Z) : near E G x ∩ D ⊆ C := by
  obtain ⟨y,i,z,l,d,u,v⟩ := c.through j
  have t := two_only (a.bound C k c x j o) (mem_inter.mpr ⟨u,k i⟩)
    (mem_inter.mpr ⟨v,k l⟩) d
  rw [t]
  exact insert_subset i (singleton_subset_iff.mpr l)

theorem Branches.flexible (a : Branches E G D Z) (k : C ⊆ D) (c : OddCycle E G C)
    (j : x ∈ C) (o : x ∉ Z) : x ∈ flex E G D := by
  have d := a.high x (k j)
  have f := a.bound C k c x j o
  have n : ¬ near E G x ⊆ D := fun v => by
    rw [inter_eq_left.mpr v] at f
    omega
  exact mem_flex.mpr ⟨k j,not_subset.mp n⟩

theorem Sparse.consecutive (s : Sparse E G Z) (h : Graph E G B D) (c : OddCycle E G C) :
    ∃ x ∈ C, ∃ y ∈ C, x ∉ Z ∧ y ∉ Z ∧ y ∈ near E G x := by
  by_contra n
  apply c.conflict h
  refine ⟨fun x => decide (x ∈ Z),?_⟩
  intro e i
  obtain ⟨g,u⟩ := mem_filter.mp i
  obtain ⟨x,y,d,t⟩ := card_eq_two.mp (h.pairs e g)
  have a : x ∈ E e := by simp [t]
  have b : y ∈ E e := by simp [t]
  have j := mem_near.mpr ⟨d.symm,e,g,a,b⟩
  refine ⟨x,y,t,?_⟩
  by_cases k : x ∈ Z
  · have l : y ∉ Z := fun m => s x k y m j
    simp [k,l]
  have l : y ∈ Z := of_not_not fun m => n ⟨x,u a,y,u b,k,m,j⟩
  simp [k,l]

end Sauer.Roots
