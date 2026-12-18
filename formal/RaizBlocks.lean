import RaizHall

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {T : β → Finset β} {x y i : β}

/-- T x is the set of available marks at x. A block is a minimal obstruction
to Hall's condition. This describes exactly the auxiliary tree components
without having to distinguish ordinary, parallel and loop edges. -/
structure Block (T : β → Finset β) (A U : Finset β) : Prop where
  inside : U ⊆ A
  few : (U.biUnion T).card < U.card
  proper : ∀ V ⊂ U, V.card ≤ (V.biUnion T).card

/-- Each mark is available at most twice. -/
def Narrow (T : β → Finset β) (A : Finset β) : Prop :=
  ∀ i, (A.filter fun x => i ∈ T x).card ≤ 2

noncomputable def blocks (T : β → Finset β) (A : Finset β) : Finset (Finset β) := by
  classical
  exact A.powerset.filter fun U => Block T A U

theorem mem_blocks : U ∈ blocks T A ↔ Block T A U := by
  classical
  simp only [blocks,mem_filter,mem_powerset]
  exact ⟨And.right,fun h => ⟨h.inside,h⟩⟩

theorem Block.nonempty (b : Block T A U) : U.Nonempty :=
  card_pos.mp ((Nat.zero_le _).trans_lt b.few)

theorem block_inside (s : U ⊆ A) (f : (U.biUnion T).card < U.card) :
    ∃ V ∈ blocks T A, V ⊆ U := by
  classical
  let W := U.powerset.filter fun V => (V.biUnion T).card < V.card
  have g : U ∈ W := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,f⟩
  obtain ⟨V,j,m⟩ := W.exists_min_image card ⟨_,g⟩
  obtain ⟨k,d⟩ := mem_filter.mp j
  have l := mem_powerset.mp k
  refine ⟨V,mem_blocks.mpr ⟨l.trans s,d,?_⟩,l⟩
  intro B r
  by_contra! h
  have g' : B ∈ W := mem_filter.mpr ⟨mem_powerset.mpr (r.1.trans l),h⟩
  exact (card_lt_card r).not_ge (m B g')

theorem near_mono (T : β → Finset β) (s : U ⊆ V) : U.biUnion T ⊆ V.biUnion T := by
  intro j u
  obtain ⟨x,g,k⟩ := mem_biUnion.mp u
  exact mem_biUnion.mpr ⟨x,s g,k⟩

theorem Block.erase_near (b : Block T A U) (xU : x ∈ U) :
    (U.erase x).biUnion T = U.biUnion T := by
  have a := b.proper _ (erase_ssubset xU)
  rw [card_erase_of_mem xU] at a
  exact eq_of_subset_of_card_le (near_mono T (erase_subset _ _))
    (by have := b.few; omega)

theorem Block.mate (b : Block T A U) (xU : x ∈ U) (h : i ∈ T x) :
    ∃ y ∈ U, y ≠ x ∧ i ∈ T y := by
  have g : i ∈ U.biUnion T := mem_biUnion.mpr ⟨_,xU,h⟩
  rw [← b.erase_near xU] at g
  obtain ⟨y,a,z⟩ := mem_biUnion.mp g
  exact ⟨y,(mem_erase.mp a).2,(mem_erase.mp a).1,z⟩

theorem two_only (h : U.card ≤ 2) (ix : x ∈ U) (iy : y ∈ U) (d : x ≠ y) :
    U = {x,y} := by
  refine (eq_of_subset_of_card_le (insert_subset ix (singleton_subset_iff.mpr iy)) ?_).symm
  rwa [card_pair_eq_two_iff.mpr d]

theorem Block.closed (b : Block T A U) (n : Narrow T A)
    (g : i ∈ U.biUnion T) (xA : x ∈ A) (k : i ∈ T x) : x ∈ U := by
  obtain ⟨y,j,h⟩ := mem_biUnion.mp g
  obtain ⟨z,l,d,v⟩ := b.mate j h
  have s := two_only (n i) (mem_filter.mpr ⟨b.inside l,v⟩)
    (mem_filter.mpr ⟨b.inside j,h⟩) d
  have a : x ∈ A.filter fun w => i ∈ T w := mem_filter.mpr ⟨xA,k⟩
  rw [s] at a
  exact (insert_subset l (singleton_subset_iff.mpr j)) a

end Sauer.Roots
