import RaizStatement

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {B Z : Finset β}

/-- The vertex and edge counts used in Corollary 3 survive deletion. -/
theorem few_hereditary (h : Graph E G B D) (z' : Branches E G D Z) (m : Few E G Z) :
    ∀ Q ⊆ G, Weak E Q 0 := by
  intro Q j
  have v : Z.card ≤ 3 ∧ (zone E G Z).card ≤ 1 := by
    rcases m with i|⟨k,w⟩
    · exact ⟨by omega,h.two_vertices i⟩
    exact ⟨k.le,w⟩
  have z : Admissible E G Z := .inr v
  have t := theorem_one (h.retain j) (z'.retain j) (z.restrict j inter_subset_left)
  have size : (Z ∩ retain E Q D).card ≤ 3 := (card_le_card inter_subset_left).trans v.1
  exact t.mono (by omega)

open Small Switches
variable {r : ℕ} {F H K : Family β}

/-- At each step select a component or union of components of a link
whose branch set on odd cycles satisfies the conditions of Theorem 1.
The data B, D and Z may be supplied by the canonical definitions. -/
inductive FewSchedule (r : ℕ) : Family β → Prop
  | empty : FewSchedule r ∅
  | step {H K : Family β} {A B D Z : Finset β}
      (n : A.Nonempty) (e : A.card + 1 = r) (c : Closed A H K)
      (g : Graph id K B D) (a : Branches id K D Z) (l : Few id K Z)
      (tail : FewSchedule r (H \ liftRows A K)) : FewSchedule r H

theorem FewSchedule.toLinks (p : FewSchedule r F) : LinkSchedule r F := by
  induction p with
  | empty => exact .empty
  | step n e c g a l _ ih => exact .step n e c (few_hereditary g a l) ih

/-- Corollary 3. -/
theorem corollary_three (p : FewSchedule r F) (sz : Uniform (r+1) F) : Paid r F :=
  p.toLinks.cover sz Subset.rfl

theorem necessary (h : Closed A F K) (live : K.Nonempty)
    (sz : Uniform (r+1) F) (e : A.card + 1 = r) (n : A.Nonempty)
    (bad : ¬Paid r F) (small : ∀ H ⊂ F, Paid r H)
    (g : Graph id K B D) (z' : Branches id K D Z) :
    3 ≤ Z.card ∧ (Z.card = 3 → 2 ≤ (zone id K Z).card) := by
  have w : ¬Few id K Z := fun m => obstruction h live sz e n bad small (few_wke g z' m)
  exact ⟨Nat.le_of_not_gt (fun l => w (.inl (by omega))),
    fun v => Nat.le_of_not_gt (fun l => w (.inr ⟨v,by omega⟩))⟩

/-- The Erdős–Sauer conclusion under the schedule of Corollary 3. -/
theorem erdos_719_few_branches :
    ∀ r : ℕ, 2 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    FewSchedule r (simplices H r) → H.IsUniform r →
    ∃ D : Finset (Finset (Fin n)), H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r k n H q h
  exact erdos_719_of_paired_schedule r k n H q.toLinks h

end Sauer.Roots
