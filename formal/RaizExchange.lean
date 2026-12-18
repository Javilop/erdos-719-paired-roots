import RaizMarks
import RaizSelection

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {B I J X Y Z L : Finset β} {x y z u v : β} {e : α}

theorem Valid.ready (a : Valid E G B D I) (h : Graph E G B D) (d : x ∈ D) :
    x ∈ B \ I := mem_sdiff.mpr ⟨h.high d, fun j => (mem_sdiff.mp (a.low j)).2 d⟩

theorem Valid.narrow (a : Valid E G B D I) (h : Graph E G B D) :
    Narrow (marks E G I) (B \ I) := by
  intro i
  by_cases k : i ∈ I
  · have s := mem_sdiff.mp (a.low k)
    refine (card_le_card ?_).trans (h.degree _ s.1 s.2)
    intro x j
    exact near_symm (mem_marks.mp (mem_filter.mp j).2).1
  have b : ((B \ I).filter fun x => i ∈ marks E G I x) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro x j
    exact k (mem_marks.mp (mem_filter.mp j).2).2
  rw [b,card_empty]
  exact Nat.zero_le _

/-- A light unmarked vertex has at most one neighbour outside the marks. -/
theorem Best.only (a : Best E G B D I) (h : Graph E G B D)
    (j : v ∈ B \ I) (d : v ∉ D) (xy : x ∈ near E G v) (xy' : x ∉ I)
    (zy : z ∈ near E G v) (zy' : z ∉ I) : x = z := by
  obtain ⟨u,i⟩ := a.has_mark j d
  obtain ⟨b,k⟩ := mem_marks.mp i
  have l := two_only (h.degree v (mem_sdiff.mp j).1 d) xy b (fun w => xy' (w.symm ▸ k))
  rw [l] at zy
  rcases mem_insert.mp zy with r|r
  · exact r.symm
  exact (zy' ((mem_singleton.mp r).symm ▸ k)).elim

theorem Best.single (a : Best E G B D I) (h : Graph E G B D)
    (j : v ∈ B \ I) (d : v ∉ D) (yD : y ∈ D) (i : v ∈ near E G y) :
    ∃ u, marks E G I v = {u} := by
  obtain ⟨u,k⟩ := a.has_mark j d
  obtain ⟨b,s⟩ := mem_marks.mp k
  have m := (mem_sdiff.mp (a.toValid.ready h yD)).2
  have l := two_only (h.degree v (mem_sdiff.mp j).1 d) (near_symm i) b
    (fun w => m (w.symm ▸ s))
  refine ⟨u,Subset.antisymm ?_ (singleton_subset_iff.mpr k)⟩
  intro x g
  obtain ⟨n,t⟩ := mem_marks.mp g
  rw [l] at n
  rcases mem_insert.mp n with q|q
  · exact (m (q ▸ t)).elim
  exact q

/-- An exchange that gains an unserved vertex must lose a served one.
The lost vertex was served only by the removed mark. -/
theorem Best.swap (a : Best E G B D I) (j : v ∈ B \ I) (d : v ∉ D)
    (yD : y ∈ D) (miss : marks E G I y = ∅) (i : v ∈ near E G y)
    (one : marks E G I v = {u}) :
    ∃ z ∈ D, marks E G I z = {u} := by
  let J := insert v (I.erase u)
  have ok : Valid E G B D J := by
    apply (a.toValid.sub (erase_subset _ _)).add (mem_sdiff.mp j).1 d
    intro w k l
    have r := (mem_marks (I := I)).mpr ⟨l,(mem_erase.mp k).2⟩
    rw [one] at r
    exact (mem_erase.mp k).1 (mem_singleton.mp r)
  have yJ : y ∈ served E G D J := mem_served.mpr ⟨yD,v,i,mem_insert_self _ _⟩
  have yI : y ∉ served E G D I := by
    intro k
    have l := (mem_filter.mp k).2
    rw [miss] at l
    exact not_nonempty_empty l
  have no : ¬served E G D I ⊆ served E G D J :=
    fun s => a.service J ok ⟨s,fun w => yI (w yJ)⟩
  obtain ⟨z,k,l⟩ := not_subset.mp no
  obtain ⟨zD,m⟩ := mem_filter.mp k
  have force (w) (t : w ∈ marks E G I z) : w = u := by
    by_contra r
    obtain ⟨n,wI⟩ := mem_marks.mp t
    exact l (mem_served.mpr ⟨zD,w,n,mem_insert_of_mem (mem_erase.mpr ⟨r,wI⟩)⟩)
  obtain ⟨w,t⟩ := m
  refine ⟨z,zD,Subset.antisymm (fun p r => mem_singleton.mpr (force p r)) ?_⟩
  exact singleton_subset_iff.mpr ((force w t) ▸ t)

end Sauer.Roots
