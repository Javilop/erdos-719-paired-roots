import RaizExchange

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {B I J X Y Z L : Finset β} {x y z u v : β} {e : α}

variable {r : Finset β → Bool → β} {p : Finset β → Bool}

/-- Two vertices with the same unique available mark form a two-vertex
block. In particular they are exactly the two designated roots. -/
theorem twin (vA : v ∈ A) (zA : z ∈ A) (d : v ≠ z)
    (T : β → Finset β) (i : T v = {u}) (j : T z = {u}) :
    {v,z} ∈ blocks T A := by
  apply mem_blocks.mpr
  refine ⟨insert_subset vA (singleton_subset_iff.mpr zA),?_,?_⟩
  · simp [i,j,d]
  intro W w
  have t := card_lt_card w
  rw [card_pair d] at t
  by_cases a : W.Nonempty
  · obtain ⟨x,g⟩ := a
    have m : u ∈ T x := by
      rcases mem_insert.mp (w.1 g) with rfl|b
      · simp [i]
      rw [mem_singleton.mp b,j]
      exact mem_singleton_self _
    have n : 0 < (W.biUnion T).card := card_pos.mpr ⟨u,mem_biUnion.mpr ⟨x,g,m⟩⟩
    omega
  rw [not_nonempty_iff_eq_empty.mp a,card_empty]
  exact Nat.zero_le _

theorem Selection.twin_order {T : β → Finset β} (h : Selection T A r)
    (c : {v,z} ∈ blocks T A) (j : T z = {u}) :
    ∃ b, r {v,z} b = v := by
  by_contra n
  have eq (b : Bool) : r {v,z} b = z := by
    rcases mem_insert.mp (h.here _ c b) with k|k
    · exact (n ⟨b,k⟩).elim
    exact mem_singleton.mp k
  have a := h.separate _ c false ((eq false).trans (eq (!false)).symm)
  rw [eq false,j] at a
  exact singleton_ne_empty u a

theorem Best.expose (a : Best E G B D I) (h : Graph E G B D)
    (j : v ∈ B \ I) (d : v ∉ D) (yD : y ∈ D)
    (miss : marks E G I y = ∅) (i : v ∈ near E G y)
    (l : Selection (marks E G I) (B \ I) r) :
    ∃ C ∈ blocks (marks E G I) (B \ I), ∃ b, r C b = v := by
  obtain ⟨u,o⟩ := a.single h j d yD i
  obtain ⟨z,k,f⟩ := a.swap j d yD miss i o
  have c := twin j (a.toValid.ready h k) (fun w => d (w.symm ▸ k)) _ o f
  exact ⟨_,c,l.twin_order c f⟩

/-- Keeping an adjacent light vertex among the roots protects a high
vertex, whether that high vertex is itself present or absent. -/
theorem Best.protects (a : Best E G B D I) (h : Graph E G B D)
    (k : U ⊆ B \ I) (i : v ∈ near E G y) (d : v ∉ D) (j : v ∈ U) :
    Protected E G U D y := by
  intro u
  obtain ⟨e,g,t⟩ := h.find i
  have sub : E e ⊆ U := by
    rw [t]
    exact insert_subset u (singleton_subset_iff.mpr j)
  refine ⟨v,d,⟨e,mem_filter.mpr ⟨g,sub⟩,t⟩,?_⟩
  intro z l c
  obtain ⟨w,n⟩ := mem_filter.mp l
  obtain ⟨x,b,s⟩ := h.flip w c
  have m : x ∈ E z := by simp [s]
  have f := a.only h (k j) d (near_symm i) (mem_sdiff.mp (k u)).2 b
    (mem_sdiff.mp (k (n m))).2
  exact f.symm ▸ m

end Sauer.Roots
