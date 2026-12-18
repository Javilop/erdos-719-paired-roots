import RaizLeaves

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {T : β → Finset β} {x y i : β}

variable {r : Finset β → Bool → β} {p : Finset β → Bool}

/-- The two designated roots in each block. A one-vertex block uses
the same unmarked vertex for both roots. -/
structure Selection (T : β → Finset β) (A : Finset β)
    (r : Finset β → Bool → β) : Prop where
  narrow : Narrow T A
  here : ∀ U ∈ blocks T A, ∀ b, r U b ∈ U
  light : ∀ U ∈ blocks T A, ∀ b, (T (r U b)).card ≤ 1
  separate : ∀ U ∈ blocks T A, ∀ b, r U b = r U (!b) → T (r U b) = ∅

theorem select_roots [Nonempty β] (n : Narrow T A) : ∃ r, Selection T A r := by
  classical
  have pick (U : Finset β) : ∃ f : Bool → β, U ∈ blocks T A →
      (∀ b, f b ∈ U) ∧ (∀ b, (T (f b)).card ≤ 1) ∧
        ∀ b, f b = f (!b) → T (f b) = ∅ := by
    by_cases h : U ∈ blocks T A
    · have a := mem_blocks.mp h
      by_cases d : 1 < U.card
      · obtain ⟨x,g,y,k,m,j,l⟩ := a.leaves n d
        refine ⟨fun b => if b then y else x, fun _ => ⟨?_,?_,?_⟩⟩
        · intro b
          cases b <;> simp [g,k]
        · intro b
          cases b <;> simp [j,l]
        · intro b
          cases b <;> simp [m,m.symm]
      obtain ⟨x,g⟩ := a.nonempty
      have z : T x = ∅ := by
        have i : T x ⊆ U.biUnion T := fun _ j => mem_biUnion.mpr ⟨_,g,j⟩
        exact card_eq_zero.mp (by have := card_le_card i; have := a.few; omega)
      exact ⟨fun _ => x,fun _ => ⟨fun _ => g,fun _ => by simp [z],fun _ _ => z⟩⟩
    exact ⟨fun _ => Classical.arbitrary β,fun j => (h j).elim⟩
  choose r spec using pick
  exact ⟨r,n,fun U i => (spec U i).1,fun U i => (spec U i).2.1,
    fun U i => (spec U i).2.2⟩

noncomputable def roots (T : β → Finset β) (A : Finset β)
    (r : Finset β → Bool → β) (p : Finset β → Bool) : Finset β :=
  (blocks T A).image fun C => r C (p C)

def opposite (p : Finset β → Bool) (C : Finset β) : Bool := !(p C)

omit [DecidableEq β] in
theorem opposite_twice (p : Finset β → Bool) : opposite (opposite p) = p := by
  funext C
  simp [opposite]

theorem Selection.inside (h : Selection T A r) (p : Finset β → Bool) :
    roots T A r p ⊆ A := by
  intro x i
  obtain ⟨C,j,rfl⟩ := mem_image.mp i
  exact (mem_blocks.mp j).inside (h.here C j _)

theorem Selection.value (h : Selection T A r) (i : U ∈ blocks T A)
    (j : x ∈ U) : x ∈ roots T A r p ↔ r U (p U) = x := by
  constructor
  · intro l
    obtain ⟨B,k,w⟩ := mem_image.mp l
    have d := (mem_blocks.mp k).unique (mem_blocks.mp i) h.narrow
      (h.here B k (p B)) (w.symm ▸ j)
    exact d ▸ w
  exact fun g => mem_image.mpr ⟨U,i,g⟩

theorem Selection.size (h : Selection T A r) (p : Finset β → Bool) :
    (roots T A r p).card = (blocks T A).card := by
  refine card_image_of_injOn ?_
  intro U i V j g
  change r U (p U) = r V (p V) at g
  exact (mem_blocks.mp i).unique (mem_blocks.mp j) h.narrow
    (h.here U i (p U)) (g.symm ▸ h.here V j (p V))

theorem Selection.distinct (h : Selection T A r) (i : x ∈ roots T A r p)
    (j : y ∈ T x) : x ∈ A \ roots T A r (opposite p) ∧ (T x).card ≤ 1 := by
  obtain ⟨C,k,rfl⟩ := mem_image.mp i
  refine ⟨mem_sdiff.mpr ⟨(mem_blocks.mp k).inside (h.here C k _),?_⟩,h.light C k _⟩
  intro z
  have a := (h.value k (h.here C k _) (p := opposite p)).mp z
  have t := h.separate C k (p C) a.symm
  rw [t] at j
  exact notMem_empty _ j

theorem Selection.assign (h : Selection T A r) (p : Finset β → Bool) :
    ∃ f : ↥(A \ roots T A r p) → β, Function.Injective f ∧ ∀ i, f i ∈ T i.val := by
  apply representatives
  intro V i
  by_contra! a
  obtain ⟨W,j,k⟩ := block_inside (i.trans sdiff_subset) a
  exact (mem_sdiff.mp (i (k (h.here W j (p W))))).2 (mem_image.mpr ⟨W,j,rfl⟩)

end Sauer.Roots
