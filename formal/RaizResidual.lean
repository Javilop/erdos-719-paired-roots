import RaizOrders
import RaizBipartite
import RaizExtend

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {B I J X Y Z L : Finset β} {x y z u v : β} {e : α}

variable {ι : Type*} [DecidableEq ι] {F : ι → Finset β} {K : Finset ι}
variable {Y₁ Y₂ : Finset β}

/-- Every residual odd cycle in the high part meets a protected vertex.
Light vertices are handled by extension of the two-colouring. -/
theorem Best.residual (a : Best E G B D I) (h : Graph E G B D)
    (u : U ⊆ B \ I) (w : W ⊆ D) (p : X ⊆ D)
    (hit : ∀ C ⊆ D, Disjoint C W → Disjoint C X → OddCycle E G C →
      ∃ x ∈ C, Protected E G U D x) :
    Strong E (zone E G ((U \ W) \ X)) 0 := by
  classical
  let T := D.filter (Protected E G U D)
  refine protected_bipartite (D := D) (T := T) (filter_subset _ _) ?_ ?_
  · intro x j
    exact ((mem_filter.mp j).2.drop w).drop p
  apply a.extend_bi h (sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans u)))
  apply h.bipartite
  intro C i c
  have d := i.trans inter_subset_right
  have v := i.trans inter_subset_left
  have k : Disjoint C W := disjoint_left.mpr fun _ j =>
    (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp (v j)).1).1).2
  have l : Disjoint C X := disjoint_left.mpr fun _ j =>
    (mem_sdiff.mp (mem_sdiff.mp (v j)).1).2
  obtain ⟨x,g,b⟩ := hit C d k l c
  exact (mem_sdiff.mp (v g)).2 (mem_filter.mpr ⟨d g,b⟩)

/-- The hypothesis of Theorem 2, using vertex sets of simple odd cycles.
The counting argument allows larger groups and even one singleton. -/
structure Controls (E : α → Finset β) (G : Finset α) (D X Y Z : Finset β)
    (F : ι → Finset β) (K : Finset ι) : Prop where
  x : X ⊆ D
  y : Y ⊆ flex E G D
  z : Z ⊆ D
  groups : Groups F K
  active : ∀ i ∈ K, F i ⊆ flex E G D
  breaks : ∀ C ⊆ D \ (X ∪ Y), OddCycle E G C →
    ∃ i ∈ K, F i ⊆ C ∧ (3 ≤ (F i).card ∨ ∃ x ∈ C, x ∈ Z)

omit [DecidableEq ι] in
theorem Controls.y_high (c : Controls E G D X Y Z F K) : Y ⊆ D :=
  fun _ j => (mem_flex.mp (c.y j)).1

/-- Choose payments from Y on at most one side. -/
noncomputable def fee (E : α → Finset β) (G : Finset α) (D U Y : Finset β) : Finset β := by
  classical
  exact Y.filter fun x => ¬ Protected E G U D x

theorem mem_fee : x ∈ fee E G D U Y ↔ x ∈ Y ∧ ¬ Protected E G U D x := by
  classical
  exact mem_filter

theorem fee_sub (E : α → Finset β) (G : Finset α) (D U Y : Finset β) :
    fee E G D U Y ⊆ Y := fun _ j => (mem_fee.mp j).1

omit [DecidableEq ι] in
theorem Orders.fee_disjoint (k : Orders E G D U V F K) (y : Y ⊆ flex E G D) :
    Disjoint (fee E G D U Y) (fee E G D V Y) := by
  refine disjoint_left.mpr ?_
  intro x i j
  obtain ⟨g,b⟩ := mem_fee.mp i
  exact (k.local_choice x (y g)).elim b (mem_fee.mp j).2

end Sauer.Roots
