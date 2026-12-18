import RaizReduction
import RaizHereditary
import RaizQuarter
import RaizNeighbours

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {B I J X Y Z L : Finset β} {x y z u v : β} {e : α}
variable {r : Finset β → Bool → β} {p : Finset β → Bool}
variable {K : Finset (Finset β)} {i j : β × β}
variable {a : β × β → Finset β} {s : β × β → Bool} {T : Finset (β × β)}


/-- The actual branch vertices lying on odd cycles, without padding. -/
noncomputable def branchesOnOdd (E : α → Finset β) (G : Finset α) (D : Finset β) :
    Finset β := by
  classical
  exact D.filter fun x => 3 ≤ (near E G x ∩ D).card ∧
    ∃ C ⊆ D, OddCycle E G C ∧ x ∈ C

omit [DecidableEq α] in
theorem mem_branchesOnOdd :
    x ∈ branchesOnOdd E G D ↔ x ∈ D ∧ 3 ≤ (near E G x ∩ D).card ∧
      ∃ C ⊆ D, OddCycle E G C ∧ x ∈ C := by
  classical
  exact mem_filter

omit [DecidableEq α] in
theorem branchesOnOdd_correct (E : α → Finset β) (G : Finset α) (B : Finset β) :
    Branches E G (retain E G B) (branchesOnOdd E G (retain E G B)) := by
  refine ⟨fun _ j => (mem_branchesOnOdd.mp j).1,fun _ j => (mem_filter.mp j).2,?_⟩
  intro C t odd x g k
  exact Nat.le_of_not_gt fun d => k (mem_branchesOnOdd.mpr ⟨t g,d,C,t,odd,g⟩)

omit [DecidableEq α] in
theorem Graph.two_vertices (h : Graph E G B D) (size : Z.card ≤ 2) :
    (zone E G Z).card ≤ 1 := by
  have eq (e) (j : e ∈ zone E G Z) : E e = Z :=
    eq_of_subset_of_card_le (mem_filter.mp j).2
      (size.trans_eq (h.pairs _ (mem_filter.mp j).1).symm)
  exact card_le_one.mpr fun _ j _ k => h.simple (mem_filter.mp j).1
    (mem_filter.mp k).1 ((eq _ j).trans (eq _ k).symm)

def Few (E : α → Finset β) (G : Finset α) (Z : Finset β) : Prop :=
  Z.card ≤ 2 ∨ Z.card = 3 ∧ (zone E G Z).card ≤ 1

theorem few_wke (h : Graph E G B D) (z' : Branches E G D Z) (m : Few E G Z) :
    Weak E G 0 := by
  have v : Z.card ≤ 3 ∧ (zone E G Z).card ≤ 1 := by
    rcases m with i|⟨k,j⟩
    · exact ⟨by omega,h.two_vertices i⟩
    exact ⟨k.le,j⟩
  exact (theorem_one h z' (.inr v)).mono (by omega)

/-- Literal graph statement of Theorem 1. Vertices are indexed by B,
rows by G. The last three assumptions say each row has two endpoints
in B and distinct rows have distinct endpoint sets. -/
theorem paired_roots (E : α → Finset β) (G : Finset α) (B : Finset β)
    (inside : ∀ i ∈ G, E i ⊆ B) (two : ∀ i ∈ G, (E i).card = 2)
    (simple : Set.InjOn E ↑G) :
    let D := retain E G B
    let Z := branchesOnOdd E G D
    (Few E G Z → Weak E G 0) ∧ (Sparse E G Z → Weak E G (Z.card/4)) := by
  have g : Graph E G B B := ⟨Subset.rfl,inside,two,simple,fun _ i k => (k i).elim⟩
  have h := g.retain (Subset.rfl : G ⊆ G)
  have z' := branchesOnOdd_correct E G B
  exact ⟨few_wke h z',fun m => theorem_one h z' (.inl m)⟩

end Sauer.Roots
