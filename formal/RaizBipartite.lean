import RaizPath

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {B I J X Y Z L : Finset β} {x y z u v : β} {e : α}

variable {f : β → Bool} {b : Bool}

/-- Components to flip when inserting x. A vertex belongs if it can be
reached from a false-coloured neighbour of x in the old graph. -/
def Reached (E : α → Finset β) (G : Finset α) (U : Finset β)
    (x : β) (f : β → Bool) (z : β) : Prop :=
  ∃ y ∈ near E G x, f y = false ∧ ∃ S ⊆ U, ∃ t, Path E G y z S t

theorem Reached.extend (a : Reached E G U x f y) (i : z ∈ U) (l : z ∈ near E G y) :
    Reached E G U x f z := by
  obtain ⟨v,g,k,S,j,t,p⟩ := a
  refine ⟨v,g,k,?_⟩
  by_cases w : z ∈ S
  · obtain ⟨W,d,m,b⟩ := p.initial w
    exact ⟨W,d.trans j,m,b⟩
  exact ⟨_,insert_subset i j,_,.extend p l w⟩

theorem reached_neighbour (h : Graph E G B D) (c : Colour E (zone E G U) f)
    (fresh : x ∉ U) (no : ∀ W ⊆ insert x U, ¬OddCycle E G W)
    (i : y ∈ U) (j : y ∈ near E G x) :
    Reached E G U x f y ↔ f y = false := by
  constructor
  · rintro ⟨z,k,m,S,d,t,p⟩
    cases t
    · exact (p.colours h c d).trans m
    exact (no _ (insert_subset_insert x d) ⟨x,z,y,S,rfl,fun a => fresh (d a),k,j,p⟩).elim
  exact fun q => ⟨y,j,q,_,singleton_subset_iff.mpr i,false,.start⟩

theorem unequal_reverse (x y : Bool) : x ≠ y → (!x) ≠ (!y) := by
  cases x <;> cases y <;> decide

/-- Two-colour the graph by inserting one vertex at a time. When its
neighbours have opposite colours, every component can be reoriented
consistently unless there is a simple odd cycle. -/
theorem Graph.bipartite (h : Graph E G B D) (no : ∀ W ⊆ U, ¬OddCycle E G W) :
    Bi E (zone E G U) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => false,?_⟩
    intro e i
    obtain ⟨g,u⟩ := mem_filter.mp i
    obtain ⟨x,k⟩ := h.live e g
    exact (notMem_empty x (u k)).elim
  | @insert x U d ih =>
    obtain ⟨f,c⟩ := ih (fun W a => no W (a.trans (subset_insert _ _)))
    let R := Reached E G U x f
    let g (v : β) := if v = x then false else if R v then !(f v) else f v
    have old (y) (i : y ∈ U) :
        g y = if R y then !(f y) else f y := by
      exact if_neg (fun m : y = x => d (m ▸ i))
    have around (y) (i : y ∈ insert x U) (j : y ∈ near E G x) : g y = true := by
      have u := (mem_insert.mp i).resolve_left (mem_near.mp j).1
      have z : R y ↔ f y = false := reached_neighbour h c d no u j
      rw [old y u]
      by_cases k : R y
      · rw [if_pos k,z.mp k]
        rfl
      rw [if_neg k]
      exact Bool.eq_true_of_not_eq_false (fun q => k (z.mpr q))
    refine ⟨g,?_⟩
    intro e l
    obtain ⟨j,u⟩ := mem_filter.mp l
    obtain ⟨y,z,neq,ends⟩ := card_eq_two.mp (h.pairs e j)
    have ye : y ∈ E e := by simp [ends]
    have ze : z ∈ E e := by simp [ends]
    have link := mem_near.mpr ⟨neq.symm,e,j,ye,ze⟩
    have val : g x = false := if_pos rfl
    refine ⟨y,z,ends,?_⟩
    rcases mem_insert.mp (u ye) with rfl|a
    · rw [val,around z (u ze) link]
      decide
    rcases mem_insert.mp (u ze) with rfl|b
    · rw [val,around y (u ye) (near_symm link)]
      decide
    have e' := h.separated c a b link
    rw [old y a,old z b]
    by_cases q : R y
    · have rz : R z := Reached.extend q b link
      rw [if_pos q,if_pos rz]
      exact unequal_reverse _ _ e'
    have nz : ¬R z := fun w => q (Reached.extend w a (near_symm link))
    rw [if_neg q,if_neg nz]
    exact e'

end Sauer.Roots
