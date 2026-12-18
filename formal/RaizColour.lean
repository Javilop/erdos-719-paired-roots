import RaizRows

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

/-- A proper two-colouring, including the requirement of two distinct
endpoints for each row. -/
def Colour (E : α → Finset β) (G : Finset α) (f : β → Bool) : Prop :=
  ∀ e ∈ G, ∃ x y, E e = {x,y} ∧ f x ≠ f y

def Bi (E : α → Finset β) (G : Finset α) : Prop :=
  ∃ f, Colour E G f

theorem Bi.sub (h : Bi E G) (i : P ⊆ G) : Bi E P := by
  obtain ⟨f,c⟩ := h
  exact ⟨f,fun e j => c e (i j)⟩

/-- All neighbours of x outside the cover C. -/
def spare (E : α → Finset β) (G : Finset α) (C : Finset β) (x : β) : Finset β :=
  ((G.filter fun e => x ∈ E e).biUnion E) \ C

variable {x y : β} {f : β → Bool}

theorem mem_spare :
    y ∈ spare E G C x ↔ (∃ e ∈ G, x ∈ E e ∧ y ∈ E e) ∧ y ∉ C := by
  simp only [spare, mem_sdiff, mem_biUnion, mem_filter, and_assoc]

theorem Colour.edge (h : Colour E G f) {e : α} (g : e ∈ G) (a : x ∈ E e) :
    ∃ z, E e = {x,z} ∧ f x ≠ f z := by
  obtain ⟨u,v,b,c⟩ := h e g
  rw [b] at a
  rcases mem_insert.mp a with rfl|a
  · exact ⟨_,b,c⟩
  rw [mem_singleton.mp a]
  exact ⟨u,b.trans (pair_comm _ _),Ne.symm c⟩

theorem Colour.spare_edge (h : Colour E G f) (j : x ∈ C) (k : y ∈ spare E G C x) :
    ∃ e ∈ G, E e = {x,y} ∧ f x ≠ f y := by
  obtain ⟨⟨e,g,a,b⟩,d⟩ := mem_spare.mp k
  obtain ⟨z,u,v⟩ := h.edge g a
  rw [u] at b
  rcases mem_insert.mp b with rfl|b
  · exact (d j).elim
  rw [mem_singleton.mp b]
  exact ⟨_,g,u,v⟩

theorem Colour.exists_min (h : Colour E G f) :
    ∃ C, Pays E G C ∧ ∀ D, Pays E G D → C.card ≤ D.card := by
  classical
  have some : ∃ n : ℕ, ∃ C, Pays E G C ∧ C.card = n := by
    refine ⟨_,G.biUnion E,?_,rfl⟩
    intro e g
    obtain ⟨x,y,b,_⟩ := h e g
    have a : x ∈ E e := b.symm ▸ (mem_insert_self _ _)
    exact ⟨_,a,mem_biUnion.mpr ⟨e,g,a⟩⟩
  obtain ⟨C,c,k⟩ := Nat.find_spec some
  refine ⟨C,c,fun D z => ?_⟩
  rw [k]
  exact Nat.find_min' some ⟨D,z,rfl⟩

/-- In a monochromatic part of a minimum cover, replacing vertices by
all their neighbours outside C cannot decrease the size of the cover. -/
theorem Colour.mono_bound (h : Colour E G f) (c : Pays E G C)
    (m : ∀ D, Pays E G D → C.card ≤ D.card)
    (i : U ⊆ C) (b : Bool) (mono : ∀ x ∈ U, f x = b) :
    U.card ≤ (U.biUnion (spare E G C)).card := by
  let T := U.biUnion (spare E G C)
  have pay : Pays E G ((C \ U) ∪ T) := by
    intro e g
    obtain ⟨x,a,j⟩ := c e g
    by_cases z : x ∈ U
    · obtain ⟨y,eq,neq⟩ := h.edge g a
      have u : y ∈ E e := by simp [eq]
      have r : y ∉ U := fun k => neq ((mono _ z).trans (mono _ k).symm)
      refine ⟨_,u,?_⟩
      by_cases v : y ∈ C
      · exact mem_union_left _ (mem_sdiff.mpr ⟨v,r⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨x,z,mem_spare.mpr ⟨⟨e,g,a,u⟩,v⟩⟩)
    exact ⟨_,a,mem_union_left _ (mem_sdiff.mpr ⟨j,z⟩)⟩
  have a := (m _ pay).trans (card_union_le _ _)
  rw [card_sdiff_of_subset i] at a
  have w := card_le_card i
  change U.card ≤ T.card
  omega

end Sauer.Roots
