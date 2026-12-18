import RaizClosure

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {B Z X Y : Finset β} {H F : Finset (Finset β)}


/-- The matching, exemption and cover written directly for a simple
edge set H on B. In particular the cover lies in the ground set. -/
def GraphBound (B : Finset β) (H : Finset (Finset β)) (d : ℕ) : Prop :=
  ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
    ∃ C ⊆ B, C.card ≤ M.card + d ∧ ∀ e ∈ H, e ∉ M → ∃ x ∈ e, x ∈ C

omit [DecidableEq α] in
theorem Weak.materialize (g : Weak id H d) (inside : ∀ e ∈ H, e ⊆ B) :
    GraphBound B H d := by
  obtain ⟨M,C,⟨j,m,c⟩,k⟩ := g
  refine ⟨M,j,?_,C ∩ B,inter_subset_right,(card_le_card inter_subset_left).trans k,?_⟩
  · intro e i f t ne
    exact disjoint_left.mpr fun x l v => ne (m _ i _ t _ l v)
  intro e i t
  obtain ⟨x,l,v⟩ := c e (mem_sdiff.mpr ⟨i,t⟩)
  exact ⟨_,l,mem_inter.mpr ⟨v,inside e i l⟩⟩

omit [DecidableEq α] in
/-- The two clauses of Theorem 1 with all counts evaluated in H. -/
theorem paper_one (B : Finset β) (H : Finset (Finset β))
    (inside : ∀ e ∈ H, e ⊆ B) (pairs : ∀ e ∈ H, e.card = 2) :
    let D := B.filter fun x => 3 ≤ (near id H x).card
    let Z := branchesOnOdd id H D
    ((Z.card ≤ 2 ∨ Z.card = 3 ∧ (H.filter fun e => e ⊆ Z).card ≤ 1) →
      GraphBound B H 0) ∧
    ((∀ x ∈ Z, ∀ y ∈ Z, y ∉ near id H x) → GraphBound B H (Z.card/4)) := by
  have t := paired_roots id H B inside pairs (fun _ _ _ _ eq => eq)
  exact ⟨fun h => (t.1 h).materialize inside,fun h => (t.2 h).materialize inside⟩

omit [DecidableEq α] in
/-- Theorem 2 for actual groups of pairs and triples. The proof allows
overlap with paid vertices and does not require X and Y to be disjoint. -/
theorem paper_two (B : Finset β) (H : Finset (Finset β))
    (inside : ∀ e ∈ H, e ⊆ B) (pairs : ∀ e ∈ H, e.card = 2)
    (X Y Z : Finset β) (F : Finset (Finset β)) :
    let D := B.filter fun x => 3 ≤ (near id H x).card
    X ⊆ D → Y ⊆ flex id H D → Z ⊆ D →
    (∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint i j) →
    (∀ i ∈ F, i.card = 2 ∨ i.card = 3) → (∀ i ∈ F, i ⊆ flex id H D) →
    (∀ C ⊆ D \ (X ∪ Y), OddCycle id H C →
      ∃ i ∈ F, i ⊆ C ∧ (i.card = 3 ∨ ∃ x ∈ C, x ∈ Z)) →
    GraphBound B H (X.card + (Y.card + Z.card)/2) := by
  intro D h u z dis size valid cycles
  have g : Graph id H B B := ⟨Subset.rfl,inside,pairs,fun _ _ _ _ eq => eq,
    fun _ i k => (k i).elim⟩
  have s (i) (j : i ∈ F) : 2 ≤ i.card := by rcases size _ j with v|v <;> omega
  have groups : Groups id F := by
    refine ⟨?_,fun i j => card_pos.mp ((by decide : 0 < 2).trans_le (s _ j)),?_⟩
    · intro i j k l x t w
      exact of_not_not fun d => disjoint_left.mp (dis i j k l d) t w
    intro i j _ _ k _
    exact ((s _ j).not_gt k).elim
  have c : Controls id H D X Y Z id F := by
    refine ⟨h,u,z,groups,valid,?_⟩
    intro C i k
    obtain ⟨v,j,l,w⟩ := cycles _ i k
    exact ⟨_,j,l,w.imp_left Eq.ge⟩
  exact (theorem_two (g.retain Subset.rfl) c).materialize inside

end Sauer.Roots
