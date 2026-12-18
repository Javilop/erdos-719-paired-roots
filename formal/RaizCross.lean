import RaizBudget

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

/-- Combine the matching on V with the cover on U.
The latter may skip rows in the incoming matching. -/
theorem Frame.splice (h : Frame E G A U V P)
    (n : N ⊆ zone E G V) (m : Match E N)
    (c : Pays E (zone E G U \ N) D) :
    Witness E G (P ∪ N) ((A \ U) ∪ D) ∧
      ((A \ U) ∪ D).card + N.card ≤ (P ∪ N).card + D.card := by
  have sep : ∀ e ∈ N, Clear E P e := by
    intro e i f j x u v
    exact h.avoids f j x v ((mem_filter.mp (n i)).2 u)
  have dis : Disjoint P N := by
    refine disjoint_left.mpr ?_
    intro e i j
    obtain ⟨x,u⟩ := h.used e i
    exact sep e j e i x u u
  refine ⟨⟨union_subset h.rows (n.trans (zone_sub E G V)), h.mat.glue m sep, ?_⟩, ?_⟩
  · intro e i
    obtain ⟨g,b⟩ := mem_sdiff.mp i
    have pe : e ∉ P := fun t => b (mem_union_left _ t)
    have ne : e ∉ N := fun t => b (mem_union_right _ t)
    rcases h.split e g pe with z|z
    · obtain ⟨v,x,y⟩ := z
      exact ⟨v,x,mem_union_left _ y⟩
    · obtain ⟨v,x,y⟩ := c e (mem_sdiff.mpr ⟨z,ne⟩)
      exact ⟨v,x,mem_union_right _ y⟩
  · rw [card_union_of_disjoint dis]
    have a := h.price
    have b := card_union_le (A \ U) D
    omega

theorem Routed.use (h : Routed E G A U V)
    (n : N ⊆ zone E G V) (m : Match E N)
    (c : Pays E (zone E G U \ N) D) (price : D.card ≤ N.card + d) :
    Weak E G d := by
  obtain ⟨P,p⟩ := h
  obtain ⟨w,b⟩ := p.splice n m c
  exact ⟨_,_,w,by omega⟩

/-- Twice the signed cost of one assembled witness is bounded by the sum
of the signed costs on the two residual systems, even if some are negative. -/
theorem cross (h : Routed E G A U V) (k : Routed E G A V U)
    (p : P ⊆ zone E G U) (mp : Match E P) (c : Pays E (zone E G U) C)
    (q : Q ⊆ zone E G V) (mq : Match E Q) (b : Pays E (zone E G V) D) :
    ∃ M B, Witness E G M B ∧
      2 * B.card + P.card + Q.card ≤ 2 * M.card + C.card + D.card := by
  obtain ⟨I,i⟩ := h
  obtain ⟨J,j⟩ := k
  obtain ⟨wi,bi⟩ := i.splice q mq (c.sub sdiff_subset)
  obtain ⟨wj,bj⟩ := j.splice p mp (b.sub sdiff_subset)
  by_cases a : C.card + P.card ≤ D.card + Q.card
  · exact ⟨_,_,wi,by omega⟩
  · exact ⟨_,_,wj,by omega⟩

theorem cross_allowance (h : Routed E G A U V) (k : Routed E G A V U)
    (r : Strong E (zone E G U) d) (s : Strong E (zone E G V) t) :
    Weak E G ((d+t)/2) := by
  obtain ⟨P,p,mp,C,c,i⟩ := r
  obtain ⟨Q,q,mq,D,b,j⟩ := s
  obtain ⟨M,B,w,f⟩ := cross h k p mp c q mq b
  exact ⟨M,B,w,by omega⟩

end Sauer.Roots
