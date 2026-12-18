import RaizReps

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {γ : Type*} [DecidableEq γ] {a : β → γ} {s : β → Bool} {v w : γ}

/-- The selected side gets a literal in every group. The opposite side
gets a literal in every group of size at least three. -/
def Satisfies (E : α → Finset β) (P : Finset α) (a : β → γ) (s : β → Bool)
    (b : γ → Bool) : Prop :=
  ∀ e ∈ P, (∃ x ∈ E e, b (a x) = s x) ∧
    (3 ≤ (E e).card → ∃ x ∈ E e, b (a x) ≠ s x)

omit [DecidableEq α] in
theorem Groups.small (h : Groups E P) (t : Twice (P.biUnion E) a)
    (size : ∀ e ∈ P, ¬ 3 ≤ (E e).card) (s : β → Bool) :
    ∃ b, Satisfies E P a s b := by
  obtain ⟨r,j,k⟩ := h.choose t
  refine ⟨Function.extend (fun i => a (r i)) (fun i => s (r i)) (fun _ => false),?_⟩
  intro e i
  exact ⟨⟨_,j ⟨e,i⟩,k.extend_apply _ _ _⟩,fun l => (size _ i l).elim⟩

/-- The change of coordinates used to impose opposite literals. -/
def twist (p q z : Bool) : Bool := if p = q then !z else z

theorem twist_eq (p q z w : Bool) : twist p q z = w ↔ z = twist p q w := by
  cases p <;> cases q <;> cases z <;> cases w <;> decide

theorem twist_opposite (p q z : Bool) : twist p q z = p ↔ z ≠ q := by
  cases p <;> cases q <;> cases z <;> decide

variable {x y : β} {b : γ → Bool} {e : α}

omit [DecidableEq α] [DecidableEq β] in
theorem unfuse (h : Satisfies E P
    (fun z => if a z = a x then a y else a z)
    (fun z => if a z = a x then twist (s x) (s y) (s z) else s z) b) :
    Satisfies E P a s (fun v => if v = a x then twist (s x) (s y) (b (a y)) else b v) := by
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
theorem reinsert (i : x ∈ E e) (j : y ∈ E e) (d : a x ≠ a y)
    (h : Satisfies E (P.erase e)
      (fun z => if a z = a x then a y else a z)
      (fun z => if a z = a x then twist (s x) (s y) (s z) else s z) b) :
    ∃ f, Satisfies E P a s f := by
  let f (v : γ) := if v = a x then twist (s x) (s y) (b (a y)) else b v
  have c : f (a x) = s x ↔ f (a y) ≠ s y := by
    simp only [f,if_pos rfl,if_neg d.symm,twist_opposite]
  refine ⟨f,fun z u => ?_⟩
  by_cases k : z = e
  · subst z
    by_cases w : f (a y) = s y
    · exact ⟨⟨_,j,w⟩,fun _ => ⟨_,i,fun v => c.mp v w⟩⟩
    exact ⟨⟨_,i,c.mpr w⟩,fun _ => ⟨_,j,w⟩⟩
  exact unfuse (x := x) (y := y) (a := a) (s := s) h z (mem_erase.mpr ⟨k,u⟩)

end Sauer.Roots
