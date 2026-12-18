import RaizFault

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {γ : Type*} [DecidableEq γ] {a : β → γ} {s : β → Bool} {v w : γ}
variable {x y : β} {e : α} {b : γ → Bool}

variable {L Y : Finset β} {fav : β → Prop}


/-- The extra assumption rules out a one-row circuit with identical signs. -/
def Pivot (E : α → Finset β) (P : Finset α) (a : β → γ) (s : β → Bool)
    (fav : β → Prop) : Prop :=
  ∀ i ∈ P, (E i).card = 2 → ∀ j ∈ P, (E j).card = 2 →
    ∀ x ∈ E i, ∀ y ∈ E j, x ≠ y → a x = a y → s x = s y →
      i ≠ j ∧ (fav x ∨ fav y)

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
theorem Pivot.sub (p : Pivot E P a s fav) (j : Q ⊆ P) :
    Pivot E Q a s fav := fun _ i k _ z => p _ (j i) k _ (j z)

theorem Tight.pivot (u : Tight E Q a) (g : Groups E Q)
    (t : Twice (Q.biUnion E) a) (n : ¬∃ b, SplitAll E Q a s b)
    {i j : α} (z : i ∈ Q) (w : j ∈ Q) (d : i ≠ j)
    (m : x ∈ E i) (k : y ∈ E j) (h : a x = a y) (l : s x = s y) (v : fav x) :
    FlexiblePlan E Q a s fav := by
  refine ⟨{x},fun b' q => ?_,fun L => ?_⟩
  · rw [mem_singleton.mp q]
    exact ⟨v,i,z,m,u.pair _ z⟩
  by_cases r : x ∈ L
  · obtain ⟨p,c,f⟩ := u.fault g t n z
    refine ⟨p,?_,?_,?_⟩
    · intro e o
      by_cases q : e = i
      · subst e
        exact ⟨x,m,f _ m⟩
      exact (c _ (mem_erase.mpr ⟨q,o⟩)).1
    · intro e o l'
      by_cases q : e = i
      · subst e
        exact .inr ⟨u.pair _ z,.inl ⟨_,m,mem_singleton_self _,r⟩⟩
      exact .inl ((c _ (mem_erase.mpr ⟨q,o⟩)).2 l')
    intro q o f'
    exact (f' ((mem_singleton.mp o).symm ▸ r)).elim
  obtain ⟨p,c,f⟩ := u.fault g t n w
  refine ⟨p,?_,?_,?_⟩
  · intro e o
    by_cases q : e = j
    · subst e
      exact ⟨y,k,f _ k⟩
    exact (c _ (mem_erase.mpr ⟨q,o⟩)).1
  · intro e o l'
    by_cases q : e = j
    · subst e
      exact .inr ⟨u.pair _ w,.inr ⟨_,mem_singleton_self _,r⟩⟩
    exact .inl ((c _ (mem_erase.mpr ⟨q,o⟩)).2 l')
  intro q o _
  rw [mem_singleton.mp o]
  refine ⟨?_,i,z,m,u.pair _ z,(c _ (mem_erase.mpr ⟨d,z⟩)).2 (u.pair _ z).ge⟩
  rw [h,l]
  exact f _ k

theorem Tight.solve (u : Tight E Q a) (g : Groups E Q)
    (t : Twice (Q.biUnion E) a) (p : Pivot E Q a s fav) : FlexiblePlan E Q a s fav := by
  by_cases h : ∃ b, SplitAll E Q a s b
  · obtain ⟨_,v⟩ := h
    exact v.plans fav
  obtain ⟨x,m,y,k,d,e',v⟩ := u.repeat_pos g t h
  obtain ⟨i,z,l⟩ := mem_biUnion.mp m
  obtain ⟨j,w,r⟩ := mem_biUnion.mp k
  obtain ⟨ne,q⟩ := p _ z (u.pair _ z) _ w (u.pair _ w) _ l _ r d e' v
  rcases q with fx|fy
  · exact u.pivot g t h z w ne l r e' v fx
  exact u.pivot g t h w z ne.symm r l e'.symm v.symm fy

end Sauer.Roots
