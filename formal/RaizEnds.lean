import RaizOrient

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {B I J X Y Z L : Finset β} {x y z u v : β} {e : α}

variable {K : Finset (Finset β)}

omit [DecidableEq α] in
theorem Branches.avoid (z : Branches E G D Z) (h : Graph E G B D)
    (u : C ⊆ D) (o : OddCycle E G C) (k : (Z ∩ C).card ≤ 1) :
    ∃ F ∈ corridors E G D Z, F ⊆ C ∧ (3 ≤ F.card ∨ ∃ x ∈ C, x ∈ Z) := by
  obtain ⟨x,i,y,j,p,q,d⟩ := (small_sparse k).consecutive h o
  exact z.group u o i (fun v => p (mem_inter.mpr ⟨v,i⟩)) j
    (fun v => q (mem_inter.mpr ⟨v,j⟩)) d

omit [DecidableEq α] in
theorem Branches.left_paid (z : Branches E G D Z) (h : Graph E G B D)
    (a : Best E G B D I) (u : U ⊆ B \ I)
    (t : Orders E G D U V id K) (j : corridors E G D Z ⊆ K) :
    Strong E (zone E G (U \ Z)) 0 := by
  rw [← (show (U \ Z) \ ∅ = U \ Z from sdiff_empty)]
  apply a.residual h u z.inside (empty_subset _)
  intro C w d _ c
  have zero : Z ∩ C = ∅ := disjoint_iff_inter_eq_empty.mp d.symm
  obtain ⟨F,k,l,b⟩ := z.avoid h w c (by simp [zero])
  rcases b with b|⟨x,i,v⟩
  · obtain ⟨x,i,m⟩ := t.first_side F (j k) b
    exact ⟨_,l i,m⟩
  exact (disjoint_left.mp d i v).elim

omit [DecidableEq α] in
theorem Branches.right_protected (z : Branches E G D Z) (h : Graph E G B D)
    (a : Best E G B D I) (v : V ⊆ B \ I)
    (t : Orders E G D U V id K) (j : corridors E G D Z ⊆ K)
    (size : Z.card = 2) (m : x ∈ Z) (o : Protected E G V D x) :
    Strong E (zone E G V) 0 := by
  have w : Strong E (zone E G ((V \ ∅) \ ∅)) 0 := by
    apply a.residual h v (empty_subset _) (empty_subset _)
    intro C r _ _ c
    by_cases b : x ∈ C
    · exact ⟨_,b,o⟩
    have d : Z ∩ C ⊂ Z := ⟨inter_subset_left,fun y => b (mem_inter.mp (y m)).2⟩
    have n := card_lt_card d
    obtain ⟨F,k,l,_⟩ := z.avoid h r c (by omega)
    obtain ⟨y,i,g⟩ := t.second_side F (j k)
    exact ⟨_,l i,g⟩
  simpa using w

theorem Branches.right_cut (z : Branches E G D (E e)) (h : Graph E G B D)
    (a : Best E G B D I) (v : V ⊆ B \ I)
    (t : Orders E G D U V id K) (j : corridors E G D (E e) ⊆ K)
    (g : e ∈ G) : Strong E (zone E G V \ {e}) 0 := by
  classical
  rw [← zone_cut]
  let T := D.filter (Protected E G V D)
  refine protected_bipartite (D := D) (T := T) (filter_subset _ _) ?_ ?_
  · intro x r
    exact (mem_filter.mp r).2.cut z.inside
  have q : G \ {e} ⊆ G := sdiff_subset
  apply (h.sub q).bipartite
  intro C r c
  have k := c.mono q
  have inside := a.high_cycle h ((r.trans sdiff_subset).trans v) k
  obtain ⟨x,i,y,b,o,u,d⟩ := (h.cut g).consecutive (h.sub q) c
  obtain ⟨F,n,l,_⟩ := z.group inside k i o b u (near_mono_graph q _ d)
  obtain ⟨w,m,p⟩ := t.second_side F (j n)
  exact (mem_sdiff.mp (r (l m))).2 (mem_filter.mpr ⟨inside (l m),p⟩)

end Sauer.Roots
