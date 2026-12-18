import RaizRows

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

/-- A matching loses at most one row per unavailable vertex when restricted. -/
theorem restrict_cost (q : Q ⊆ zone E G W) (m : Match E Q) (U : Finset β) :
    Q.card ≤ (Q ∩ zone E G U).card + (W \ U).card := by
  let R := Q ∩ zone E G U
  have pick : ∀ i : ↥(Q \ R), ∃ x : ↥(W \ U), x.val ∈ E i.val := by
    intro i
    obtain ⟨a,b⟩ := mem_sdiff.mp i.property
    obtain ⟨g,w⟩ := mem_filter.mp (q a)
    have h : ¬ E i.val ⊆ U := fun t => b (mem_inter.mpr ⟨a,mem_filter.mpr ⟨g,t⟩⟩)
    obtain ⟨x,e,r⟩ := not_subset.mp h
    exact ⟨⟨x,mem_sdiff.mpr ⟨w e,r⟩⟩,e⟩
  choose f hits using pick
  have cost : (Q \ R).card ≤ (W \ U).card := by
    refine card_le_card_of_injective (f := f) ?_
    intro i j eq
    refine Subtype.ext (m i.val (mem_sdiff.mp i.property).1
      j.val (mem_sdiff.mp j.property).1 _ (hits i) ?_)
    rw [eq]
    exact hits j
  have sub : R ⊆ Q := inter_subset_left
  rw [card_sdiff_of_subset sub] at cost
  change Q.card ≤ R.card + (W \ U).card
  omega

/-- Section 9. Finance the payments in W by the surviving part of Q. -/
theorem restore (live : Live E G) (q : Q ⊆ zone E G W) (m : Match E Q)
    (h : Strong E (zone E G (U \ W)) d) :
    Strong E (zone E G U) (W.card - Q.card + d) := by
  obtain ⟨P,p,i,C,c,j⟩ := h
  let R := Q ∩ zone E G U
  have sub : R ⊆ Q := inter_subset_left
  have rs : R ⊆ zone E G U := inter_subset_right
  have sep := clear_drop (sub.trans q) p
  have hi : Live E R := fun _ a => live _ ((zone_sub E G U) (rs a))
  have dis := apart hi sep
  refine ⟨R ∪ P,union_subset rs (p.trans (zone_mono sdiff_subset)),
    (m.sub sub).glue i sep, _, cover_add c, ?_⟩
  rw [card_union_of_disjoint dis]
  have pay := card_union_le (W ∩ U) C
  have saved : Q.card ≤ R.card + (W \ U).card := restrict_cost q m U
  rw [card_sdiff,inter_comm U W] at saved
  have z : (W ∩ U).card ≤ W.card := card_le_card inter_subset_left
  omega

/-- The deletion sets in the theorem need only meet the stated total budget.
The two sides may use different local matchings to finance their payments. -/
theorem paid_cross (h : Routed E G A U V) (k : Routed E G A V U)
    (live : Live E G) (p : P ⊆ zone E G C) (mp : Match E P)
    (q : Q ⊆ zone E G D) (mq : Match E Q)
    (r : Strong E (zone E G (U \ C)) d)
    (s : Strong E (zone E G (V \ D)) t) :
    Weak E G ((C.card - P.card + d + (D.card - Q.card + t))/2) :=
  cross_allowance h k (restore live p mp r) (restore live q mq s)

variable {X Y Z Y₁ Y₂ : Finset β}

/-- Section 9, with W = X ∪ Z in the first system and W = X in the second.
The split charge for Y is made at most once in total. -/
theorem refined (h : Routed E G A U V) (k : Routed E G A V U) (live : Live E G)
    (p : P ⊆ zone E G (X ∪ Z)) (mp : Match E P)
    (q : Q ⊆ zone E G X) (mq : Match E Q)
    (dis : Disjoint Y₁ Y₂) (pay : Y₁ ∪ Y₂ ⊆ Y)
    (r : Strong E (zone E G ((U \ (X ∪ Z)) \ Y₁)) 0)
    (s : Strong E (zone E G ((V \ X) \ Y₂)) 0) :
    Weak E G (((X ∪ Z).card - P.card + (X.card - Q.card) + Y.card)/2) := by
  have b := paid_cross h k live p mp q mq r.add_cost s.add_cost
  have e := card_le_card pay
  rw [card_union_of_disjoint dis] at e
  exact b.mono (by omega)


/-- The accounting in Section 8, after the odd cycles on both sides have
been dealt with by deleting protected vertices incident to leaves. -/
theorem payments (h : Routed E G A U V) (k : Routed E G A V U)
    (dis : Disjoint Y₁ Y₂) (pay : Y₁ ∪ Y₂ ⊆ Y)
    (r : Strong E (zone E G ((U \ (X ∪ Z)) \ Y₁)) 0)
    (s : Strong E (zone E G ((V \ X) \ Y₂)) 0) :
    Weak E G (X.card + (Y.card + Z.card)/2) := by
  have b := cross_allowance h k r.add_cost.add_cost s.add_cost.add_cost
  have e := card_le_card pay
  rw [card_union_of_disjoint dis] at e
  have a := card_union_le X Z
  exact b.mono (by omega)

end Sauer.Roots
