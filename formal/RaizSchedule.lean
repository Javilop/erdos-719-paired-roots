import RaizLink

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

open Small Switches
variable {r : ℕ} {F H K M R S : Family β} {T : Finset β}

/-- Section 16. The inductive hypothesis is needed only for a subfamily
avoiding all the selected rows. -/
theorem Closed.pay (h : Closed A F K) (w : Weak id K 0)
    (sz : Uniform (r+1) F) (e : A.card + 1 = r) (n : A.Nonempty)
    (tail : ∀ H ⊆ F, (∀ T ∈ H, A ⊆ T → T \ A ∉ K) → Paid r H) : Paid r F := by
  obtain ⟨M,j,p,R,s,c,b⟩ := w.pairs (fun U i => core_size sz e U (h.rows i))
  have sub := j.trans h.rows
  obtain ⟨N,ns,pn,B,bs,bc,bn⟩ :=
    tail (unpaid F (payments A M R)) (filter_subset _ _)
      (fun _ u a => Closed.remaining n c u a)
  obtain ⟨pm,eq⟩ := lift_pack sub p
  have within : N ⊆ F := fun _ x => (mem_filter.mp (ns x)).1
  apply pack_glue (lift_sub sub) within ((h.clear n j c).mono Subset.rfl ns) pm pn
  let L := payments A M R
  refine ⟨L ∪ B,?_,?_,?_⟩
  · intro X x
    exact (mem_union.mp x).elim (payment_size sz e sub s X) (bs X)
  · intro T t
    by_cases g : ∃ X ∈ L, X ⊆ T
    · obtain ⟨X,x,z⟩ := g
      exact ⟨X,mem_union_left _ x,z⟩
    obtain ⟨X,x,z⟩ := bc _ (mem_filter.mpr ⟨t,g⟩)
    exact ⟨X,mem_union_right _ x,z⟩
  rw [eq,Nat.mul_add]
  exact (card_union_le _ _).trans (Nat.add_le_add (payment_cost e b) bn)

/-- A minimal counterexample has no nonempty component with a weak
Kőnig--Egerváry witness. -/
theorem obstruction (h : Closed A F K) (live : K.Nonempty)
    (sz : Uniform (r+1) F) (e : A.card + 1 = r) (n : A.Nonempty)
    (bad : ¬Paid r F) (small : ∀ H ⊂ F, Paid r H) : ¬Weak id K 0 := by
  intro w
  apply bad
  apply h.pay w sz e n
  intro H s clear
  apply small H
  refine ⟨s,?_⟩
  intro j
  obtain ⟨U,u⟩ := live
  obtain ⟨d,a⟩ := at_core.mp (h.rows u)
  apply clear _ (j a) subset_union_left
  have eq : (A ∪ U) \ A = U := by
    ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun z => z.1.resolve_left z.2,fun m => ⟨.inr m,disjoint_right.mp d m⟩⟩
  rwa [eq]

/-- Every subset of the chosen link component must be WKE, allowing
earlier steps to remove extra rows. -/
inductive LinkSchedule (r : ℕ) : Family β → Prop
  | empty : LinkSchedule r ∅
  | step {H K : Family β} {A : Finset β} (n : A.Nonempty) (e : A.card + 1 = r)
      (c : Closed A H K) (w : ∀ R ⊆ K, Weak id R 0)
      (tail : LinkSchedule r (H \ liftRows A K)) : LinkSchedule r H

theorem LinkSchedule.cover (q : LinkSchedule r H) (sz : Uniform (r+1) H) (s : F ⊆ H) :
    Paid r F := by
  induction q generalizing F with
  | empty =>
    have : F = ∅ := Subset.antisymm s (empty_subset _)
    subst F
    exact ⟨∅,Subset.rfl,by simp [Packed],∅,by simp [Uniform],by simp [Covers],by simp⟩
  | @step H K A n e c w _ ih =>
    apply (c.shrink s).pay (w _ inter_subset_left) (fun _ u => sz _ (s u)) e n
    intro X x clear
    apply ih (fun _ i => sz _ (mem_sdiff.mp i).1)
    intro T j
    refine mem_sdiff.mpr ⟨s (x j),?_⟩
    intro p
    obtain ⟨U,u,rfl⟩ := mem_image.mp p
    have d := (at_core.mp (c.rows u)).1
    have v := (at_core (A := A) (U := U)).mpr ⟨d,x j⟩
    apply clear _ j subset_union_left
    have eq : (A ∪ U) \ A = U := by
      ext z
      simp only [mem_sdiff,mem_union]
      exact ⟨fun a => a.1.resolve_left a.2,fun m => ⟨.inr m,disjoint_right.mp d m⟩⟩
    rw [eq]
    exact mem_inter.mpr ⟨u,v⟩

/-- The official conclusion, restricted to a hereditary link schedule. -/
theorem erdos_719_of_paired_schedule :
    ∀ r : ℕ, 2 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    LinkSchedule r (simplices H r) → H.IsUniform r →
    ∃ D : Finset (Finset (Fin n)), H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) := by
  intro r _ n H q h
  obtain ⟨P,sub,p,C,cc,hit,ct⟩ := q.cover (fun _ u => (simplex.mp u).1) Subset.rfl
  obtain ⟨D,hd,dt⟩ := partition_of_packing h sub p
  have := after_cover h cc hit
  exact ⟨D,hd,by omega⟩

end Sauer.Roots
