import RaizPath

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {B I J X Y Z L : Finset β} {x y z u v : β} {e : α}

variable {f : β → Bool} {b : Bool}

/-- Two distinct neighbours of v in the indicated set. -/
def Through (E : α → Finset β) (G : Finset α) (U : Finset β) (v : β) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ x ∈ near E G v ∧ y ∈ near E G v

theorem Through.mono (a : Through E G U v) (i : U ⊆ V) : Through E G V v := by
  obtain ⟨x,g,y,j,d,k,w⟩ := a
  exact ⟨_,i g,_,i j,d,k,w⟩

theorem Path.odd_distinct (p : Path E G x y U true) : x ≠ y := by
  generalize eq : true = b at p
  cases p with
  | start => contradiction
  | extend q _ d => exact fun g => d (g ▸ q.left)

theorem Path.first (p : Path E G x y U b) (d : x ≠ y) :
    ∃ z ∈ U, z ∈ near E G x := by
  induction p with
  | start => exact (d rfl).elim
  | @extend w v S _ _ i _ ih =>
    by_cases g : x = w
    · exact ⟨_,mem_insert_self _ _,g.symm ▸ i⟩
    obtain ⟨_,j,k⟩ := ih g
    exact ⟨_,mem_insert_of_mem j,k⟩

theorem Path.last (p : Path E G x y U b) (d : x ≠ y) :
    ∃ z ∈ U, z ∈ near E G y := by
  cases p with
  | start => exact (d rfl).elim
  | extend p i _ =>
    exact ⟨_,mem_insert_of_mem p.right,near_symm i⟩

theorem Path.through (p : Path E G x y U b) (j : v ∈ U) (l : v ≠ x) (r : v ≠ y) :
    Through E G U v := by
  induction p with
  | start => exact (l (mem_singleton.mp j)).elim
  | @extend w z S _ p i d ih =>
    have u := (mem_insert.mp j).resolve_left r
    by_cases g : v = w
    · subst v
      obtain ⟨v,a,e⟩ := p.last l.symm
      exact ⟨v,mem_insert_of_mem a,z,mem_insert_self _ _,fun f => d (f ▸ a),e,i⟩
    exact (ih u g).mono (subset_insert _ _)

theorem OddCycle.through (c : OddCycle E G U) (j : v ∈ U) : Through E G U v := by
  obtain ⟨x,y,z,S,rfl,d,i,k,p⟩ := c
  have l := p.odd_distinct
  have sy := mem_insert_of_mem (b := x) p.left
  have sz := mem_insert_of_mem (b := x) p.right
  rcases mem_insert.mp j with rfl|u
  · exact ⟨_,sy,_,sz,l,i,k⟩
  by_cases a : v = y
  · subst v
    obtain ⟨w,j,m⟩ := p.first l
    exact ⟨x,mem_insert_self _ _,w,mem_insert_of_mem j,fun g => d (g.symm ▸ j),near_symm i,m⟩
  by_cases b : v = z
  · subst v
    obtain ⟨w,j,m⟩ := p.last l
    exact ⟨x,mem_insert_self _ _,w,mem_insert_of_mem j,fun g => d (g.symm ▸ j),near_symm k,m⟩
  exact (p.through u a b).mono (subset_insert _ _)

theorem OddCycle.conflict (c : OddCycle E G U) (h : Graph E G B D) (b : Bi E (zone E G U)) :
    False := by
  obtain ⟨x,y,z,S,rfl,_,i,k,p⟩ := c
  obtain ⟨f,w⟩ := b
  have a := colour_flip (h.separated w (mem_insert_self _ _) (mem_insert_of_mem p.left) i)
  have d := colour_flip (h.separated w (mem_insert_self _ _) (mem_insert_of_mem p.right) k)
  have m := p.colours h w (subset_insert x S)
  have n : f z = !(f y) := m
  rw [← a] at d
  exact (show (!(f y)) ≠ f y from by cases f y <;> decide) (n.symm.trans d)

end Sauer.Roots
