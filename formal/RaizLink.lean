import RaizBudget
import LinkEnd

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

open Small Switches
variable {r : ℕ} {F H K M R S : Family β} {T : Finset β}

/-- A union of components of a graph link. In a family of two-sets,
Touch means precisely that the two edges meet. -/
structure Closed (A : Finset β) (F K : Family β) : Prop where
  rows : K ⊆ core A F
  closed : ∀ U ∈ K, ∀ V ∈ core A F, Touch U V → V ∈ K

theorem Closed.shrink (h : Closed A F K) (j : H ⊆ F) :
    Closed A H (K ∩ core A H) := by
  refine ⟨inter_subset_right,?_⟩
  intro U i V v t
  exact mem_inter.mpr ⟨h.closed U (mem_inter.mp i).1 V (core_mono j v) t,v⟩

/-- Turn vertices into singleton faces, and disjoint edge rows into a
packing of two-sets. -/
theorem Weak.pairs (w : Weak id K 0) (sz : Uniform 2 K) :
    ∃ M ⊆ K, Packed M ∧ ∃ R, Uniform 1 R ∧ Covers (K \ M) R ∧ R.card ≤ 1 * M.card := by
  obtain ⟨M,C,⟨j,p,c⟩,b⟩ := w
  refine ⟨M,j,?_,C.image (fun x => ({x} : Finset β)),?_,?_,?_⟩
  · intro U u V v t
    obtain ⟨W,a,g,k⟩ := t.common (show U.card = 1+1 from sz U (j u))
    obtain ⟨x,i⟩ := card_pos.mp (by omega : 0 < W.card)
    exact p U u V v x (g i) (k i)
  · intro X l
    obtain ⟨x,_,rfl⟩ := mem_image.mp l
    exact card_singleton _
  · intro U u
    obtain ⟨x,i,k⟩ := c U u
    exact ⟨_,mem_image_of_mem _ k,singleton_subset_iff.mpr i⟩
  exact card_image_le.trans (by omega)

theorem Closed.remaining (n : A.Nonempty) (cov : Covers (K \ M) R)
    (u : T ∈ unpaid F (payments A M R)) (s : A ⊆ T) : T \ A ∉ K := by
  intro i
  by_cases q : T \ A ∈ M
  · obtain ⟨a,y⟩ := n
    refine not_paid u _ (mem_union_right _ (mem_biUnion.mpr
      ⟨_,q,mem_image_of_mem (fun a => (A ∪ (T \ A)).erase a) y⟩)) ?_
    rw [union_sdiff_of_subset s]
    exact erase_subset _ _
  obtain ⟨X,x,r⟩ := cov _ (mem_sdiff.mpr ⟨i,q⟩)
  have d : Disjoint A X := Disjoint.mono_right r disjoint_sdiff
  have z := mem_image_of_mem (fun U => A ∪ U) (mem_filter.mpr ⟨x,d⟩)
  exact not_paid u _ (mem_union_left _ z) (union_subset s (r.trans sdiff_subset))

/-- The selected components are sufficient. All rows touching a packed
member lie outside the residual family. -/
theorem Closed.clear (h : Closed A F K) (n : A.Nonempty) (m : M ⊆ K)
    (cov : Covers (K \ M) R) : Small.Apart (liftRows A M) (unpaid F (payments A M R)) := by
  intro X i T j t
  obtain ⟨U,u,rfl⟩ := mem_image.mp i
  by_cases s : A ⊆ T
  · have q : T \ A ∈ core A F := mem_image.mpr
      ⟨T,mem_filter.mpr ⟨(mem_filter.mp j).1,s⟩,rfl⟩
    have d := (at_core.mp (h.rows (m u))).1
    have b : Touch (A ∪ U) (A ∪ (T \ A)) := by rwa [union_sdiff_of_subset s]
    exact Closed.remaining n cov j s
      (h.closed U (m u) _ q (lift_touch d (at_core.mp q).1 b))
  obtain ⟨a,y,z⟩ := not_subset.mp s
  exact not_paid j _ (mem_union_right _ (mem_biUnion.mpr
    ⟨_,u,mem_image_of_mem (fun a => (A ∪ U).erase a) y⟩))
    (t.side (mem_union_left U y) z)

end Sauer.Roots
