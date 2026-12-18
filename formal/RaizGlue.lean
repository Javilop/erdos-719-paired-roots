import RaizPlan

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {γ : Type*} [DecidableEq γ] {a : β → γ} {s : β → Bool} {v w : γ}
variable {x y : β} {e : α} {b : γ → Bool}

variable {L Y : Finset β} {fav : β → Prop}


omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
theorem Plan.enlarge {R : Finset α} {Z : Finset β} {f : γ → Bool}
    (p : Plan E Q a s Y L b) (i : Q ⊆ R) (j : Y ⊆ Z)
    (k : ∀ i ∈ Q, ∀ x ∈ E i, f (a x) = b (a x)) :
    (∀ i ∈ Q, ∃ x ∈ E i, f (a x) = s x) ∧
    (∀ i ∈ Q, 2 ≤ (E i).card →
      (∃ x ∈ E i, f (a x) ≠ s x) ∨
      ((E i).card = 2 ∧ ((∃ x ∈ E i, x ∈ Z ∧ x ∈ L) ∨ ∃ x ∈ Z, x ∉ L))) ∧
    ∀ x ∈ Y, x ∉ L → f (a x) = s x ∧
      ∃ i ∈ R, x ∈ E i ∧ (E i).card = 2 ∧ ∃ y ∈ E i, f (a y) ≠ s y := by
  refine ⟨?_,?_,?_⟩
  · intro r u
    obtain ⟨z,l,v⟩ := p.pos _ u
    exact ⟨_,l,(k _ u _ l).trans v⟩
  · intro r u w
    rcases p.neg _ u w with ⟨x,l,d⟩|⟨v,z⟩
    · exact .inl ⟨_,l,(k _ u _ l) ▸ d⟩
    refine .inr ⟨v,?_⟩
    rcases z with ⟨x,l,d,t⟩|⟨x,d,t⟩
    · exact .inl ⟨_,l,j d,t⟩
    exact .inr ⟨_,j d,t⟩
  intro x r w
  obtain ⟨v,m,l,n,c,z,d,t⟩ := p.rescue _ r w
  exact ⟨(k _ l _ n).trans v,_,i l,n,c,_,d,(k _ l _ d) ▸ t⟩

theorem Tight.glue (u : Tight E Q a) (g : Groups E P) (j : Q ⊆ P)
    (t : Twice (P.biUnion E) a)
    (p : FlexiblePlan E Q a s fav) (q : FlexiblePlan E (P \ Q) a s fav) :
    FlexiblePlan E P a s fav := by
  obtain ⟨Y,h,r⟩ := p
  obtain ⟨Z,k,z⟩ := q
  refine ⟨Y ∪ Z,?_,?_⟩
  · intro x l
    rcases mem_union.mp l with i|i
    · obtain ⟨w,e,m,v,d⟩ := h _ i
      exact ⟨w,_,j m,v,d⟩
    obtain ⟨w,e,m,v,d⟩ := k _ i
    exact ⟨w,_,(mem_sdiff.mp m).1,v,d⟩
  intro L
  obtain ⟨b,v⟩ := r L
  obtain ⟨c,w⟩ := z L
  let f (x) := if x ∈ (Q.biUnion E).image a then b x else c x
  have left := v.enlarge (f := f) j (subset_union_left (s₂ := Z))
    (fun e i x l => if_pos (mem_image_of_mem _ (mem_biUnion.mpr ⟨e,i,l⟩)))
  have right := w.enlarge (f := f) sdiff_subset (subset_union_right (s₁ := Y))
    (fun _ i _ l => if_neg (u.outside g j t (mem_sdiff.mp i).1 (mem_sdiff.mp i).2 l))
  refine ⟨f,?_,?_,?_⟩
  · intro i l
    by_cases m : i ∈ Q
    · exact left.1 i m
    exact right.1 i (mem_sdiff.mpr ⟨l,m⟩)
  · intro i l
    by_cases m : i ∈ Q
    · exact left.2.1 i m
    exact right.2.1 i (mem_sdiff.mpr ⟨l,m⟩)
  intro x i
  exact Or.elim (mem_union.mp i) (left.2.2 x) (right.2.2 x)

/-- Every minimal tight subsystem is a circuit, including loops and
parallel edges. Strict Hall inequalities on the remaining pairs let us
enforce the split simultaneously with all larger rows. -/
theorem Groups.plans (g : Groups E P) (t : Twice (P.biUnion E) a)
    (p : Pivot E P a s fav) : FlexiblePlan E P a s fav := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases w : Forest E P a
    · obtain ⟨_,h⟩ := g.exact_forest t w s
      exact h.plans fav
    obtain ⟨Q,j,k⟩ := not_forest w
    have d : P \ Q ⊂ P := by
      obtain ⟨e,i⟩ := k.live
      exact ⟨sdiff_subset,fun l => (mem_sdiff.mp (l (j i))).2 i⟩
    have sub (V) (z : V ⊆ P) : Twice (V.biUnion E) a := by
      apply t.sub
      intro x i
      obtain ⟨e,l,n⟩ := mem_biUnion.mp i
      exact mem_biUnion.mpr ⟨_,z l,n⟩
    exact k.glue g j t (k.solve (g.sub j) (sub _ j) (p.sub j))
      (ih _ d (g.sub d.1) (sub _ d.1) (p.sub d.1))

end Sauer.Roots
