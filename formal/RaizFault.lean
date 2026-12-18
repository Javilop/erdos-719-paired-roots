import RaizConflict

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {γ : Type*} [DecidableEq γ] {a : β → γ} {s : β → Bool} {v w : γ}
variable {x y : β} {e : α} {b : γ → Bool}

variable {L Y : Finset β} {fav : β → Prop}


/-- In a minimal inconsistent tight family we may prescribe the only
row whose two literals are simultaneously positive. -/
theorem Tight.fault (u : Tight E Q a) (g : Groups E Q)
    (t : Twice (Q.biUnion E) a) (n : ¬∃ b, SplitAll E Q a s b)
    (i : e ∈ Q) :
    ∃ b, SplitAll E (Q.erase e) a s b ∧ ∀ x ∈ E e, b (a x) = s x := by
  have sub : (Q.erase e).biUnion E ⊆ Q.biUnion E := by
    intro w k
    obtain ⟨r,j,l⟩ := mem_biUnion.mp k
    exact mem_biUnion.mpr ⟨_,(mem_erase.mp j).2,l⟩
  obtain ⟨p,h⟩ := (g.sub (erase_subset _ _)).exact_forest (t.sub sub)
    (u.forest _ (erase_ssubset i)) s
  by_cases pos : ∃ x ∈ E e, p (a x) = s x
  · refine ⟨p,h,fun x k => of_not_not fun d => n ⟨p,?_⟩⟩
    intro j z
    by_cases v : j = e
    · subst j
      exact ⟨pos,fun _ => ⟨x,k,d⟩⟩
    exact h _ (mem_erase.mpr ⟨v,z⟩)
  refine ⟨_,split_flip h (fun j k => u.pair j (mem_erase.mp k).2),?_⟩
  intro x l
  have neq : p (a x) ≠ s x := fun v => pos ⟨x,l,v⟩
  exact (by cases h : p (a x) <;> cases g : s x <;> simp_all : (!(p (a x))) = s x)

/-- Y designates a light position from one of the two rows at each
exception. Membership in L selects that row for failure, nonmembership
selects the other one and gives the position a negative partner. -/
structure Plan (E : α → Finset β) (P : Finset α) (a : β → γ) (s : β → Bool)
    (Y L : Finset β) (b : γ → Bool) : Prop where
  pos : ∀ i ∈ P, ∃ x ∈ E i, b (a x) = s x
  neg : ∀ i ∈ P, 2 ≤ (E i).card →
    (∃ x ∈ E i, b (a x) ≠ s x) ∨
    ((E i).card = 2 ∧ ((∃ x ∈ E i, x ∈ Y ∧ x ∈ L) ∨ ∃ x ∈ Y, x ∉ L))
  rescue : ∀ x ∈ Y, x ∉ L → b (a x) = s x ∧
    ∃ i ∈ P, x ∈ E i ∧ (E i).card = 2 ∧ ∃ y ∈ E i, b (a y) ≠ s y

def FlexiblePlan (E : α → Finset β) (P : Finset α) (a : β → γ) (s : β → Bool)
    (fav : β → Prop) : Prop :=
  ∃ Y, (∀ x ∈ Y, fav x ∧ ∃ i ∈ P, x ∈ E i ∧ (E i).card = 2) ∧
    ∀ L, ∃ b, Plan E P a s Y L b

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
theorem SplitAll.plans (g : SplitAll E P a s b) (fav : β → Prop) :
    FlexiblePlan E P a s fav := by
  refine ⟨∅,by simp,fun _ => ⟨b,fun _ i => (g _ i).1,?_,by simp⟩⟩
  exact fun _ i k => .inl ((g _ i).2 k)

end Sauer.Roots
