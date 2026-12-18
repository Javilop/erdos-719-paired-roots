import RaizPeel

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {B I J X Y Z L : Finset β} {x y z u v : β} {e : α}

/-- The vertex neighbourhood. Loops are excluded. -/
def near (E : α → Finset β) (G : Finset α) (x : β) : Finset β :=
  ((G.filter fun e => x ∈ E e).biUnion E).erase x

theorem mem_near : y ∈ near E G x ↔ y ≠ x ∧ ∃ e ∈ G, x ∈ E e ∧ y ∈ E e := by
  simp only [near, mem_erase, mem_biUnion, mem_filter, and_assoc]

theorem near_symm (h : y ∈ near E G x) : x ∈ near E G y := by
  obtain ⟨d,e,g,i,j⟩ := mem_near.mp h
  exact mem_near.mpr ⟨d.symm,e,g,j,i⟩

/-- B is the ground set. D includes every vertex of degree at least three. -/
structure Graph (E : α → Finset β) (G : Finset α) (B D : Finset β) : Prop where
  high : D ⊆ B
  range : ∀ e ∈ G, E e ⊆ B
  pairs : ∀ e ∈ G, (E e).card = 2
  simple : Set.InjOn E (↑G)
  degree : ∀ x ∈ B, x ∉ D → (near E G x).card ≤ 2

theorem Graph.live (h : Graph E G B D) : Live E G := by
  intro i j
  exact card_pos.mp (by rw [h.pairs i j]; decide)

theorem Graph.scope (h : Graph E G B D) (i : y ∈ near E G x) : y ∈ B := by
  obtain ⟨_,e,g,_,k⟩ := mem_near.mp i
  exact h.range e g k

theorem Graph.flip (h : Graph E G B D) (g : e ∈ G) (i : x ∈ E e) :
    ∃ y ∈ near E G x, E e = {x,y} := by
  obtain ⟨u,v,k,c⟩ := card_eq_two.mp (h.pairs e g)
  rw [c] at i
  rcases mem_insert.mp i with rfl|a
  · exact ⟨_,mem_near.mpr ⟨k.symm,e,g,by simp [c],by simp [c]⟩,c⟩
  rw [mem_singleton.mp a]
  exact ⟨_,mem_near.mpr ⟨k,e,g,by simp [c],by simp [c]⟩,c.trans (pair_comm _ _)⟩

theorem Graph.ends (h : Graph E G B D) (g : e ∈ G)
    (i : x ∈ E e) (j : y ∈ E e) (d : x ≠ y) : E e = {x,y} := by
  obtain ⟨z,_,c⟩ := h.flip g i
  rw [c] at j
  rcases mem_insert.mp j with q|q
  · exact (d q.symm).elim
  rw [mem_singleton.mp q,c]

theorem Graph.find (h : Graph E G B D) (i : y ∈ near E G x) :
    ∃ e ∈ G, E e = {x,y} := by
  obtain ⟨d,e,g,j,k⟩ := mem_near.mp i
  exact ⟨e,g,h.ends g j k d.symm⟩

/-- High vertices with a light neighbour. -/
def flex (E : α → Finset β) (G : Finset α) (D : Finset β) : Finset β :=
  D.filter fun x => (near E G x \ D).Nonempty

theorem mem_flex :
    x ∈ flex E G D ↔ x ∈ D ∧ ∃ y ∈ near E G x, y ∉ D := by
  simp only [flex,mem_filter,Finset.Nonempty,mem_sdiff]

/-- At each vertex the auxiliary incidence system records the marked
neighbours. Its right side is always light. -/
def marks (E : α → Finset β) (G : Finset α) (I : Finset β) (x : β) : Finset β :=
  near E G x ∩ I

theorem mem_marks : y ∈ marks E G I x ↔ y ∈ near E G x ∧ y ∈ I := mem_inter

end Sauer.Roots
