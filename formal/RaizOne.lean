import RaizClasses
import RaizTheorem

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {B I J X Y Z L : Finset β} {x y z u v : β} {e : α}

omit [DecidableEq α] in
theorem Branches.group (a : Branches E G D Z) (k : C ⊆ D) (c : OddCycle E G C)
    (i : x ∈ C) (o : x ∉ Z) (j : y ∈ C) (v : y ∉ Z) (d : y ∈ near E G x) :
    ∃ U ∈ corridors E G D Z, U ⊆ C ∧ (3 ≤ U.card ∨ ∃ z ∈ C, z ∈ Z) := by
  let U := corridor E G D Z x
  have xi : x ∈ U := mem_corridor.mpr
    ⟨a.flexible k c i o,o,Together.refl _ _ _ _⟩
  have take (z) (l : z ∈ C) (m : z ∉ Z) (q : z ∈ near E G x) : z ∈ U :=
    mem_corridor.mpr ⟨a.flexible k c l m,m,a.link (k i) o (k l) m q⟩
  have yi := take _ j v d
  have large : 2 ≤ U.card := one_lt_card.mpr ⟨_,yi,_,xi,(mem_near.mp d).1⟩
  have e : U ∈ corridors E G D Z := mem_corridors.mpr ⟨⟨x,k i,rfl⟩,large⟩
  have sub : U ⊆ C := fun _ g => ((mem_corridor.mp g).2.2 _ k c).mp i
  refine ⟨U,e,sub,?_⟩
  by_cases z : ∃ t ∈ C, t ∈ Z
  · exact .inr z
  left
  obtain ⟨w,u,r,l,t,f,g⟩ := c.through i
  have p := take _ u (fun b => z ⟨_,u,b⟩) f
  have q := take _ l (fun b => z ⟨_,l,b⟩) g
  by_contra! h
  have exact_two := two_only (by omega : U.card ≤ 2) p q t
  rw [exact_two] at xi
  rcases mem_insert.mp xi with b|b
  · exact (mem_near.mp f).1 b.symm
  exact (mem_near.mp g).1 (mem_singleton.mp b).symm

omit [DecidableEq α] in
theorem Branches.sparse_controls (a : Branches E G D Z) (h : Graph E G B D)
    (s : Sparse E G Z) :
    Controls E G D ∅ ∅ Z id (corridors E G D Z) := by
  refine ⟨empty_subset _,empty_subset _,a.inside,corridor_groups _ _ _ _,?_,?_⟩
  · intro U i
    exact corridor_sub i
  intro C k c
  obtain ⟨x,i,y,j,b,d,g⟩ := s.consecutive h c
  exact a.group (k.trans sdiff_subset) c i b j d g

/-- Section 10, without a cardinality restriction on the independent
set of branch vertices. This is the bound obtained directly by Theorem 2. -/
theorem sparse_half (h : Graph E G B D) (a : Branches E G D Z) (s : Sparse E G Z) :
    Weak E G (Z.card/2) := by
  simpa using theorem_two h (a.sparse_controls h s)

/-- Theorem 1 for at most one branch vertex on odd cycles. -/
theorem one_branch (h : Graph E G B D) (a : Branches E G D Z) (l : Z.card ≤ 1) :
    Weak E G 0 :=
  (sparse_half h a (small_sparse l)).mono (by omega)

end Sauer.Roots
