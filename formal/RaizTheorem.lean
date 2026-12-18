import RaizCharges
import RaizMates

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {B I J X Y Z L : Finset β} {x y z u v : β} {e : α}

variable {ι : Type*} [DecidableEq ι] {F : ι → Finset β} {K : Finset ι}
variable {Y₁ Y₂ : Finset β}

omit [DecidableEq β] in
theorem empty_weak (E : α → Finset β) (d : ℕ) : Weak E ∅ d := by
  refine ⟨∅,∅,⟨Subset.rfl,?_,?_⟩,by simp⟩
  · intro e i
    exact (notMem_empty e i).elim
  intro e i
  exact (notMem_empty e (mem_sdiff.mp i).1).elim

/-- Theorem 2 of Paired roots in graph links. The graph is any finite
simple graph presented by an indexed family of two-element sets. -/
theorem theorem_two (h : Graph E G B D) (c : Controls E G D X Y Z F K) :
    Weak E G (X.card + (Y.card + Z.card)/2) := by
  by_cases g : G.Nonempty
  · obtain ⟨e,i⟩ := g
    obtain ⟨x,_⟩ := h.live e i
    let : Nonempty α := ⟨e⟩
    let : Nonempty β := ⟨x⟩
    obtain ⟨_,_,_,_,_,s,t,k,w,u,v⟩ := c.sides h
    exact payments s t k w u v
  rw [not_nonempty_iff_eq_empty.mp g]
  exact empty_weak E _

/-- The stronger inequality in Section 9. Use any matchings, in
particular maximum matchings, on X together with Z and on X. -/
theorem theorem_two_refined (h : Graph E G B D) (c : Controls E G D X Y Z F K)
    (p : P ⊆ zone E G (X ∪ Z)) (i : Match E P)
    (q : Q ⊆ zone E G X) (j : Match E Q) :
    Weak E G (((X ∪ Z).card - P.card + (X.card - Q.card) + Y.card)/2) := by
  by_cases g : G.Nonempty
  · obtain ⟨e,k⟩ := g
    obtain ⟨x,_⟩ := h.live e k
    let : Nonempty α := ⟨e⟩
    let : Nonempty β := ⟨x⟩
    obtain ⟨_,_,_,_,_,s,t,l,w,u,v⟩ := c.sides h
    exact refined s t h.live p i q j l w u v
  rw [not_nonempty_iff_eq_empty.mp g]
  exact empty_weak E _

end Sauer.Roots
