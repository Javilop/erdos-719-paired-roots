import RaizBlocks
import Mathlib.Combinatorics.Enumerative.DoubleCounting

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {T : β → Finset β} {x y i : β}

/-- Distinct minimal obstructions use disjoint vertices. -/
theorem Block.unique (b : Block T A U) (c : Block T A V) (n : Narrow T A)
    (j : x ∈ U) (k : x ∈ V) : U = V := by
  by_cases s : U ⊆ V
  · exact Subset.antisymm s (by
      by_contra v
      exact b.few.not_ge (c.proper U ⟨s,v⟩))
  have a : U ∩ V ⊂ U := ⟨inter_subset_left,fun i => s (i.trans inter_subset_right)⟩
  have d : U \ V ⊂ U := ⟨sdiff_subset,fun i => (mem_sdiff.mp (i j)).2 k⟩
  have sep : Disjoint ((U ∩ V).biUnion T) ((U \ V).biUnion T) := by
    refine disjoint_left.mpr ?_
    intro z g f
    obtain ⟨w,p,r⟩ := mem_biUnion.mp f
    exact (mem_sdiff.mp p).2
      (c.closed n (near_mono T inter_subset_right g) (b.inside (mem_sdiff.mp p).1) r)
  have size := card_le_card (union_subset (near_mono T a.1) (near_mono T d.1))
  rw [card_union_of_disjoint sep] at size
  have e := b.proper _ a
  have f := b.proper _ d
  have t := b.few
  have g : (U ∩ V).card ≤ U.card := card_le_card inter_subset_left
  rw [card_sdiff,inter_comm V U] at f
  omega

theorem Block.degree (b : Block T A U) (n : Narrow T A) :
    (∑ x ∈ U, (T x).card) ≤ (U.biUnion T).card * 2 := by
  let r (x i : β) := i ∈ T x
  let W := U.biUnion T
  have top (x) (j : x ∈ U) : W.bipartiteAbove r x = T x := by
    ext z
    rw [mem_bipartiteAbove]
    exact ⟨And.right,fun k => ⟨mem_biUnion.mpr ⟨x,j,k⟩,k⟩⟩
  calc
    _ = ∑ x ∈ U, (W.bipartiteAbove r x).card :=
      sum_congr rfl fun x j => congrArg card (top x j).symm
    _ = ∑ i ∈ W, (U.bipartiteBelow r i).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ ≤ ∑ _i ∈ W, 2 := by
      refine sum_le_sum fun i _ => ?_
      exact (card_le_card (filter_subset_filter _ b.inside)).trans (n i)
    _ = _ := by simp [W]

theorem Block.alone (b : Block T A U) (j : x ∈ U) (z : T x = ∅) : U = {x} := by
  have m : ({x} : Finset β) ⊆ U := singleton_subset_iff.mpr j
  refine Subset.antisymm ?_ m
  by_contra u
  have t := b.proper _ ⟨m,u⟩
  simp [z] at t

/-- At least two vertices of a nontrivial block have a unique mark. -/
theorem Block.leaves (b : Block T A U) (n : Narrow T A) (d : 1 < U.card) :
    ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ (T x).card = 1 ∧ (T y).card = 1 := by
  let L := U.filter fun x => (T x).card = 1
  have low : (∑ _x ∈ U, 2) ≤ ∑ x ∈ U, ((T x).card + if (T x).card = 1 then 1 else 0) := by
    refine sum_le_sum fun x i => ?_
    have a : 0 < (T x).card := card_pos.mpr (nonempty_iff_ne_empty.mpr fun k => by
      rw [b.alone i k] at d
      simp at d)
    split <;> omega
  rw [sum_add_distrib,← sum_filter] at low
  simp only [sum_const,smul_eq_mul,mul_one] at low
  have big : 1 < L.card := by
    have := b.degree n
    have := b.few
    unfold L
    omega
  obtain ⟨x,i,y,j,k⟩ := one_lt_card.mp big
  exact ⟨x,(mem_filter.mp i).1,y,(mem_filter.mp j).1,k,
    (mem_filter.mp i).2,(mem_filter.mp j).2⟩

end Sauer.Roots
