import RaizSigns

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {γ : Type*} [DecidableEq γ] {a : β → γ} {s : β → Bool} {v w : γ}

/-- Section 7, by contraction of forest edges. The groups may have any
sizes, subject to disjointness and at most one singleton. An occurrence
may repeat a variable with either sign, even within a group. -/
theorem Groups.signed (h : Groups E P) (t : Twice (P.biUnion E) a) (s : β → Bool) :
    ∃ b, Satisfies E P a s b := by
  induction P using Finset.strongInductionOn generalizing a s with
  | _ P ih =>
    by_cases large : ∃ e ∈ P, 3 ≤ (E e).card
    · obtain ⟨e,g,z⟩ := large
      have sub : E e ⊆ P.biUnion E := fun _ j => mem_biUnion.mpr ⟨e,g,j⟩
      obtain ⟨x,i,y,j,d⟩ := (t.sub sub).pick z
      have small : (P.erase e).biUnion E ⊆ P.biUnion E := by
        intro u q
        obtain ⟨v,l,w⟩ := mem_biUnion.mp q
        exact mem_biUnion.mpr ⟨v,(mem_erase.mp l).2,w⟩
      have gone (u) (l : u ∈ E e) : u ∉ (P.erase e).biUnion E := by
        intro q
        obtain ⟨v,k,w⟩ := mem_biUnion.mp q
        exact (mem_erase.mp k).1 (h.separate v (mem_erase.mp k).2 _ g _ w l)
      have next := t.fuse small (sub i) (gone _ i) (sub j) (gone _ j)
      obtain ⟨b,hb⟩ := ih _ (erase_ssubset g) (a := _) (h.sub (erase_subset _ _)) next
        (fun u => if a u = a x then twist (s x) (s y) (s u) else s u)
      exact reinsert i j d hb
    exact h.small t (fun e i z => large ⟨e,i,z⟩) s

end Sauer.Roots
