import RaizGraph

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {B I J X Y Z L : Finset β} {x y z u v : β} {e : α}

variable {f : β → Bool} {b : Bool}

/-- A simple path from x to y with vertex set U and length parity b.
The final flag is true for odd length. -/
inductive Path (E : α → Finset β) (G : Finset α) (x : β) :
    β → Finset β → Bool → Prop where
  | start : Path E G x x {x} false
  | extend {y z : β} {U : Finset β} {b : Bool} (walk : Path E G x y U b)
      (step : z ∈ near E G y) (fresh : z ∉ U) :
      Path E G x z (insert z U) (!b)

/-- An odd cycle is a vertex joined to both ends of a disjoint simple
odd path. The argument U is its exact vertex set. -/
def OddCycle (E : α → Finset β) (G : Finset α) (U : Finset β) : Prop :=
  ∃ x y z S, U = insert x S ∧ x ∉ S ∧ y ∈ near E G x ∧ z ∈ near E G x ∧
    Path E G y z S true

theorem Path.left (p : Path E G x y U b) : x ∈ U := by
  induction p with
  | start => simp
  | extend _ _ _ ih => exact mem_insert_of_mem ih

theorem Path.right (p : Path E G x y U b) : y ∈ U := by
  cases p with
  | start => simp
  | extend => exact mem_insert_self _ _

theorem Path.card (p : Path E G x y U b) :
    U.card % 2 = if b then 0 else 1 := by
  induction p with
  | start => simp
  | @extend y z W t _ _ d ih =>
    rw [card_insert_of_notMem d]
    cases t <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true] at ih ⊢ <;>
      omega

theorem Path.initial (p : Path E G x y U b) (w : z ∈ U) :
    ∃ V ⊆ U, ∃ t, Path E G x z V t := by
  induction p with
  | start =>
    rw [mem_singleton.mp w]
    exact ⟨_,Subset.rfl,_,.start⟩
  | @extend y v S t p e d ih =>
    rcases mem_insert.mp w with rfl|a
    · exact ⟨_,Subset.rfl,_,.extend p e d⟩
    obtain ⟨W,j,r,h⟩ := ih a
    exact ⟨W,j.trans (subset_insert _ _),r,h⟩

theorem Graph.separated (h : Graph E G B D) (c : Colour E (zone E G U) f)
    (i : x ∈ U) (j : y ∈ U) (e : y ∈ near E G x) : f x ≠ f y := by
  obtain ⟨r,g,m⟩ := h.find e
  have sub : E r ⊆ U := by
    rw [m]
    exact insert_subset i (singleton_subset_iff.mpr j)
  obtain ⟨z,k,w⟩ := c.edge (mem_filter.mpr ⟨g,sub⟩) (show x ∈ E r by simp [m])
  have b : y ∈ ({x,z} : Finset β) := by
    rw [← k,m]
    simp
  rcases mem_insert.mp b with a|a
  · exact ((mem_near.mp e).1 a).elim
  rw [mem_singleton.mp a]
  exact w

theorem colour_flip {p q : Bool} (d : p ≠ q) : q = (!p) := by
  cases p <;> cases q <;> first | rfl | exact (d rfl).elim

theorem Path.colours (p : Path E G x y V b) (h : Graph E G B D)
    (c : Colour E (zone E G U) f) (j : V ⊆ U) :
    f y = if b then !(f x) else f x := by
  induction p with
  | start => rfl
  | @extend z v S t p e _ ih =>
    have k := (subset_insert v S).trans j
    have d := h.separated c (k p.right) (j (mem_insert_self _ _)) e
    rw [colour_flip d,ih k]
    cases t <;> simp

end Sauer.Roots
