import RaizColour
import Mathlib.Combinatorics.Hall.Finite

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

/-- Hall's theorem with an arbitrary finite domain of labels. -/
theorem representatives (P : Finset α) (T : α → Finset β)
    (bound : ∀ Q ⊆ P, Q.card ≤ (Q.biUnion T).card) :
    ∃ f : ↥P → β, Function.Injective f ∧ ∀ i, f i ∈ T i.val := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun i : ↥P => T i.val)).mp
  intro s
  have a : s.image Subtype.val ⊆ P := by
    intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact i.property
  have b := bound _ a
  rw [card_image_of_injective _ Subtype.val_injective] at b
  refine b.trans (card_le_card ?_)
  intro x h
  obtain ⟨z,k,w⟩ := mem_biUnion.mp h
  obtain ⟨i,j,rfl⟩ := mem_image.mp k
  exact mem_biUnion.mpr ⟨_,j,w⟩

variable {f : β → Bool}

/-- The two neighbourhoods of the monochromatic parts have opposite
colours. Their lower bounds therefore add without a collision. -/
theorem Colour.hall (h : Colour E G f) (c : Pays E G C)
    (m : ∀ D, Pays E G D → C.card ≤ D.card)
    (i : U ⊆ C) : U.card ≤ (U.biUnion (spare E G C)).card := by
  let L := U.filter fun x => f x = true
  let R := U.filter fun x => f x = false
  let T := spare E G C
  have l : L ⊆ U := filter_subset _ _
  have r : R ⊆ U := filter_subset _ _
  have u : L ∪ R = U := by
    ext x
    cases z : f x <;> simp [L,R,z]
  have sep : Disjoint (L.biUnion T) (R.biUnion T) := by
    refine disjoint_left.mpr ?_
    intro z a b
    obtain ⟨x,g,k⟩ := mem_biUnion.mp a
    obtain ⟨y,e,w⟩ := mem_biUnion.mp b
    obtain ⟨_,_,_,j⟩ := h.spare_edge (i (l g)) k
    obtain ⟨_,_,_,v⟩ := h.spare_edge (i (r e)) w
    rw [(mem_filter.mp g).2] at j
    rw [(mem_filter.mp e).2] at v
    cases z' : f z
    · exact v z'.symm
    · exact j z'.symm
  have al := h.mono_bound c m (l.trans i) true (fun _ z => (mem_filter.mp z).2)
  have ar := h.mono_bound c m (r.trans i) false (fun _ z => (mem_filter.mp z).2)
  rw [← u,union_biUnion,card_union_of_disjoint sep]
  exact (card_union_le L R).trans (Nat.add_le_add al ar)

end Sauer.Roots
