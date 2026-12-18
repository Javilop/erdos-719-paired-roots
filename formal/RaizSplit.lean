import RaizStrict

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {γ : Type*} [DecidableEq γ] {a : β → γ} {s : β → Bool} {v w : γ}
variable {x y : β} {e : α} {b : γ → Bool}

omit [DecidableEq α] [DecidableEq β] in
theorem exact_unfuse (h : SplitAll E P
    (fun z => if a z = a x then a y else a z)
    (fun z => if a z = a x then twist (s x) (s y) (s z) else s z) b) :
    SplitAll E P a s (fun v => if v = a x then twist (s x) (s y) (b (a y)) else b v) := by
  have swap (z : β) :
      (if a z = a x then twist (s x) (s y) (b (a y)) else b (a z)) = s z ↔
      b (if a z = a x then a y else a z) =
        if a z = a x then twist (s x) (s y) (s z) else s z := by
    by_cases i : a z = a x
    · simp only [i,if_pos,twist_eq (s x) (s y) (b (a y)) (s z)]
    simp only [if_neg i]
  intro f j
  obtain ⟨⟨u,i,k⟩,g⟩ := h _ j
  refine ⟨⟨_,i,(swap u).mpr k⟩,fun w => ?_⟩
  obtain ⟨v,t,l⟩ := g w
  exact ⟨_,t,fun z => l ((swap v).mp z)⟩

omit [DecidableEq β] in
theorem exact_reinsert (i : x ∈ E e) (j : y ∈ E e) (d : a x ≠ a y)
    (h : SplitAll E (P.erase e)
      (fun z => if a z = a x then a y else a z)
      (fun z => if a z = a x then twist (s x) (s y) (s z) else s z) b) :
    ∃ f, SplitAll E P a s f := by
  let f (v : γ) := if v = a x then twist (s x) (s y) (b (a y)) else b v
  have c : f (a x) = s x ↔ f (a y) ≠ s y := by
    simp only [f,if_pos rfl,if_neg d.symm,twist_opposite]
  refine ⟨f,fun z u => ?_⟩
  by_cases k : z = e
  · subst z
    by_cases w : f (a y) = s y
    · exact ⟨⟨_,j,w⟩,fun _ => ⟨_,i,fun v => c.mp v w⟩⟩
    exact ⟨⟨_,i,c.mpr w⟩,fun _ => ⟨_,j,w⟩⟩
  exact exact_unfuse (x := x) (y := y) (a := a) (s := s) h z (mem_erase.mpr ⟨k,u⟩)

theorem Groups.exact_forest (h : Groups E P) (t : Twice (P.biUnion E) a) (w : Forest E P a) (s : β → Bool) :
    ∃ b, SplitAll E P a s b := by
  induction P using Finset.strongInductionOn generalizing a s with
  | _ P ih =>
    by_cases large : ∃ e ∈ P, (E e).card = 2
    · obtain ⟨e,g,z⟩ := large
      have sub : E e ⊆ P.biUnion E := fun _ j => mem_biUnion.mpr ⟨e,g,j⟩
      obtain ⟨x,y,d,eq⟩ := card_eq_two.mp z
      have i : x ∈ E e := by simp [eq]
      have j : y ∈ E e := by simp [eq]
      have small : (P.erase e).biUnion E ⊆ P.biUnion E := by
        intro u q
        obtain ⟨v,l,w⟩ := mem_biUnion.mp q
        exact mem_biUnion.mpr ⟨v,(mem_erase.mp l).2,w⟩
      have gone (u) (l : u ∈ E e) : u ∉ (P.erase e).biUnion E := by
        intro q
        obtain ⟨v,k,w⟩ := mem_biUnion.mp q
        exact (mem_erase.mp k).1 (h.separate v (mem_erase.mp k).2 _ g _ w l)
      have next := t.fuse small (sub i) (gone _ i) (sub j) (gone _ j)
      obtain ⟨b,hb⟩ := ih _ (erase_ssubset g) (a := _) (h.sub (erase_subset _ _)) next (w.reduce g eq d)
        (fun u => if a u = a x then twist (s x) (s y) (s u) else s u)
      exact exact_reinsert i j (w.distinct g eq d) hb
    obtain ⟨b,v⟩ := h.signed t s
    exact ⟨b,fun e i => ⟨(v _ i).1,fun k =>
      (v _ i).2 (by have z : (E e).card ≠ 2 := fun n => large ⟨e,i,n⟩; omega)⟩⟩

end Sauer.Roots
