import RaizExchange

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {B I J X Y Z L : Finset β} {x y z u v : β} {e : α}

/-- Select one of the two ends of an unordered edge. -/
noncomputable def direction (x y : β) : Bool := by
  let choice (V : {S : Finset β // S.Nonempty}) := Classical.choose V.property
  exact decide (x = choice ⟨{x,y},⟨x,mem_insert_self _ _⟩⟩)

theorem direction_swap (d : x ≠ y) : direction x y ≠ direction y x := by
  classical
  let choice (V : {S : Finset β // S.Nonempty}) := Classical.choose V.property
  let P : {S : Finset β // S.Nonempty} := ⟨{x,y},⟨x,mem_insert_self _ _⟩⟩
  let Q : {S : Finset β // S.Nonempty} := ⟨{y,x},⟨y,mem_insert_self _ _⟩⟩
  have eq : Q = P := Subtype.ext (pair_comm y x)
  have pick : choice P ∈ ({x,y} : Finset β) := Classical.choose_spec P.property
  change decide (x = choice P) ≠ decide (y = choice Q)
  rw [eq]
  rcases mem_insert.mp pick with a|a
  · simp [a,d.symm]
  simp [mem_singleton.mp a,d]

theorem flip_ne (b : Bool) : (!b) ≠ b := by cases b <;> decide

/-- After independent maximal marks are removed, low vertices have
degree at most one. A colouring of the high part always extends. -/
theorem Best.extend_bi (a : Best E G B D I) (h : Graph E G B D)
    (k : U ⊆ B \ I) (b : Bi E (zone E G (U ∩ D))) :
    Bi E (zone E G U) := by
  classical
  obtain ⟨f,c⟩ := b
  let low (x y : β) := if y ∈ D then !(f y) else direction x y
  have pick (x) : ∃ t : Bool, (x ∈ D → t = f x) ∧
      (x ∈ U → x ∉ D → ∀ y ∈ near E G x, y ∈ U → t = low x y) := by
    by_cases sep : x ∈ U ∧ x ∉ D ∧ ∃ y ∈ near E G x, y ∈ U
    · obtain ⟨j,d,y,i,u⟩ := sep
      refine ⟨low x y,fun z => (d z).elim,fun _ _ z m w => ?_⟩
      exact congrArg (low x) (a.only h (k j) d i (mem_sdiff.mp (k u)).2
        m (mem_sdiff.mp (k w)).2)
    exact ⟨f x,fun _ => rfl,fun j d y i u => (sep ⟨j,d,y,i,u⟩).elim⟩
  choose g high tail using pick
  refine ⟨g,?_⟩
  intro e i
  obtain ⟨j,u⟩ := mem_filter.mp i
  by_cases z : E e ⊆ D
  · obtain ⟨x,y,t,v⟩ := c e (mem_filter.mpr ⟨j,subset_inter u z⟩)
    refine ⟨x,y,t,?_⟩
    rw [high x (z (by simp [t])),high y (z (by simp [t]))]
    exact v
  obtain ⟨x,n,d⟩ := not_subset.mp z
  obtain ⟨y,o,l⟩ := h.flip j n
  have yU : y ∈ U := u (by simp [l])
  refine ⟨x,y,l,?_⟩
  rw [tail x (u n) d y o yU]
  by_cases r : y ∈ D
  · rw [high y r]
    simpa only [low,if_pos r] using flip_ne (f y)
  rw [tail y yU r x (near_symm o) (u n)]
  simpa only [low,if_neg d,if_neg r] using direction_swap (mem_near.mp o).1.symm

end Sauer.Roots
