import RaizTight

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {γ : Type*} [DecidableEq γ] {a : β → γ} {s : β → Bool} {v w : γ}
variable {x y : β} {e : α} {b : γ → Bool}


omit [DecidableEq α] in
/-- If a minimal tight family is inconsistent, some variable has the
same sign at two distinct occurrences. -/
theorem Tight.repeat_pos (u : Tight E Q a) (g : Groups E Q)
    (t : Twice (Q.biUnion E) a) (n : ¬∃ b, SplitAll E Q a s b) :
    ∃ x ∈ Q.biUnion E, ∃ y ∈ Q.biUnion E, x ≠ y ∧ a x = a y ∧ s x = s y := by
  by_contra v
  obtain ⟨r,j,k⟩ := g.choose t
  let b := Function.extend (fun i => a (r i)) (fun i => s (r i)) (fun _ => false)
  have yes (i : ↥Q) : b (a (r i)) = s (r i) := k.extend_apply _ _ _
  have incl (i : ↥Q) : r i ∈ Q.biUnion E := mem_biUnion.mpr ⟨_,i.property,j i⟩
  let O := (Q.biUnion E).filter fun z => b (a z) = s z
  have inj : Set.InjOn a ↑O := by
    intro z h w l eq
    have d := mem_filter.mp h
    have f := mem_filter.mp l
    exact of_not_not fun ne => v ⟨_,d.1,_,f.1,ne,eq,d.2.symm.trans ((congrArg b eq).trans f.2)⟩
  have sub : Q.attach.image r ⊆ O := by
    intro z h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨incl i,yes i⟩
  have eq : Q.attach.image r = O := by
    apply eq_of_subset_of_card_le sub
    have ir : Function.Injective r := fun _ _ z => k (congrArg a z)
    rw [card_image_of_injective _ ir, card_attach, ← card_image_of_injOn inj]
    exact (card_le_card (image_mono a (filter_subset _ _))).trans u.small
  apply n
  refine ⟨b,fun e i => ⟨⟨_,j ⟨_,i⟩,yes _⟩,?_⟩⟩
  intro _
  have z : ¬E e ⊆ {r ⟨e,i⟩} := fun q => by
    have d := card_le_card q
    rw [u.pair _ i,card_singleton] at d
    omega
  obtain ⟨x,l,w⟩ := not_subset.mp z
  refine ⟨x,l,?_⟩
  intro c
  have d : x ∈ O := mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,i,l⟩,c⟩
  rw [← eq] at d
  obtain ⟨m,_,rfl⟩ := mem_image.mp d
  have me : m = ⟨e,i⟩ := Subtype.ext (g.separate _ m.property _ i _ (j m) l)
  exact w (mem_singleton.mpr (congrArg r me))

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
theorem split_flip (h : SplitAll E Q a s b) (p : PairRows E Q) :
    SplitAll E Q a s (fun v => !(b v)) := by
  intro e i
  obtain ⟨⟨x,j,k⟩,r⟩ := h e i
  obtain ⟨y,l,m⟩ := r (p e i).ge
  have c (z t : Bool) : z ≠ t → (!z) = t := by cases z <;> cases t <;> decide
  refine ⟨⟨_,l,c _ _ m⟩,fun _ => ⟨_,j,?_⟩⟩
  change (!(b (a x))) ≠ s x
  rw [k]
  cases s x <;> decide

end Sauer.Roots
