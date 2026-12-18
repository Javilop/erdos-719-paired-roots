import RaizEdge
import RaizSchedule

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {B I J X Y Z L : Finset β} {x y z u v : β} {e : α}

/-- Only originally high vertices need to be tested after deleting edges. -/
def retain (E : α → Finset β) (Q : Finset α) (D : Finset β) : Finset β :=
  D.filter fun x => 3 ≤ (near E Q x).card

omit [DecidableEq α] in
theorem Graph.retain (h : Graph E G B D) (i : Q ⊆ G) :
    Graph E Q B (retain E Q D) := by
  have b := h.sub i
  refine ⟨(filter_subset _ _).trans b.high,b.range,b.pairs,b.simple,?_⟩
  intro x j k
  by_cases d : x ∈ D
  · have w : ¬3 ≤ (near E Q x).card := fun g => k (mem_filter.mpr ⟨d,g⟩)
    omega
  exact b.degree x j d

omit [DecidableEq α] in
theorem Branches.retain (a : Branches E G D Z) (i : Q ⊆ G) :
    Branches E Q (retain E Q D) (Z ∩ retain E Q D) := by
  refine ⟨inter_subset_right, fun _ k => (mem_filter.mp k).2,?_⟩
  intro C k c x j d
  have g : x ∉ Z := fun t => d (mem_inter.mpr ⟨t,k j⟩)
  have f : Roots.retain E Q D ⊆ D := filter_subset _ _
  refine (card_le_card ?_).trans (a.bound C (k.trans f) (c.mono i) x j g)
  intro z w
  exact mem_inter.mpr ⟨near_mono_graph i _ (mem_inter.mp w).1,f (mem_inter.mp w).2⟩

theorem one_hereditary (h : Graph E G B D) (a : Branches E G D Z) (l : Z.card ≤ 1) :
    ∀ Q ⊆ G, Weak E Q 0 := by
  intro J i
  exact one_branch (h.retain i) (a.retain i) ((card_le_card inter_subset_left).trans l)

open Small Switches
variable {r : ℕ} {F H K : Family β}

/-- An explicit instance of the schedule in Corollary 3. -/
inductive OneSchedule (r : ℕ) : Family β → Prop
  | empty : OneSchedule r ∅
  | step {H K : Family β} {A B D Z : Finset β}
      (n : A.Nonempty) (e : A.card + 1 = r) (c : Closed A H K)
      (g : Graph id K B D) (a : Branches id K D Z) (l : Z.card ≤ 1)
      (tail : OneSchedule r (H \ liftRows A K)) : OneSchedule r H

theorem OneSchedule.toLinks (p : OneSchedule r F) : LinkSchedule r F := by
  induction p with
  | empty => exact .empty
  | step n e c g a l _ ih => exact .step n e c (one_hereditary g a l) ih

theorem one_cover (p : OneSchedule r F) (sz : Uniform (r+1) F) : Paid r F :=
  p.toLinks.cover sz Subset.rfl

/-- Erdős 719 for the subcase of Corollary 3 with at most one branch
vertex on high odd cycles in each selected component. -/
theorem erdos_719_one_branch :
    ∀ r : ℕ, 2 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    OneSchedule r (simplices H r) → H.IsUniform r →
    ∃ D : Finset (Finset (Fin n)), H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) := by
  intro r k n H q h
  exact erdos_719_of_paired_schedule r k n H q.toLinks h

end Sauer.Roots
