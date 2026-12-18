import RaizSmall

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {B I J X Y Z L : Finset β} {x y z u v : β} {e : α}
variable {r : Finset β → Bool → β} {p : Finset β → Bool}
variable {K : Finset (Finset β)} {i j : β × β}
variable {a : β × β → Finset β} {s : β × β → Bool} {T : Finset (β × β)}

variable {f : β × β → β} {H J' Y' : Finset (β × β)} {R S : Finset β}


omit [DecidableEq α] in
theorem Admissible.restrict (h : Admissible E G Z) (j : Q ⊆ G)
    (u : W ⊆ Z) : Admissible E Q W := by
  rcases h with sp|⟨size,k⟩
  · exact .inl (fun x i y t d => sp x (u i) y (u t) (near_mono_graph j x d))
  refine .inr ⟨(card_le_card u).trans size,(card_le_card ?_).trans k⟩
  intro e i
  obtain ⟨r,m⟩ := mem_filter.mp i
  exact mem_filter.mpr ⟨j r,m.trans u⟩

omit [DecidableEq α] in
theorem Branches.restrict (h : Graph E G B D) (z' : Branches E G D Z) (j : Q ⊆ G) :
    ∃ D' ⊆ D, Graph E Q B D' ∧ Branches E Q D' (Z ∩ D') := by
  let D' := D.filter fun x => 3 ≤ (near E Q x).card
  have s' : D' ⊆ D := filter_subset _ _
  have sub := h.sub j
  refine ⟨D',s',⟨s'.trans h.high,sub.range,sub.pairs,sub.simple,?_⟩,
    inter_subset_right,fun x k => (mem_filter.mp k).2,?_⟩
  · intro x i k
    by_cases v : x ∈ D
    · exact Nat.le_of_not_gt (fun n => k (mem_filter.mpr ⟨v,n⟩))
    exact sub.degree _ i v
  intro C t v x i k
  have n : x ∉ Z := fun m => k (mem_inter.mpr ⟨m,t i⟩)
  exact (card_le_card (inter_subset_inter (near_mono_graph j x) s')).trans
    (z'.bound _ (t.trans s') (v.mono j) x i n)

omit [DecidableEq α] in
theorem Graph.ground (h : Graph E G B D) : zone E G B = G :=
  filter_eq_self.mpr fun _ j => h.range _ j

omit [DecidableEq α] in
theorem Graph.discard {f : α} (h : Graph E G B D) (g : Box E G e f) :
    zone E G (B \ (E e ∪ E f)) ⊂ G := by
  refine ⟨zone_sub _ _ _,?_⟩
  intro v
  obtain ⟨x,j⟩ := h.live e g.1
  exact (mem_sdiff.mp ((mem_filter.mp (v g.1)).2 j)).2 (mem_union_left _ j)

theorem Graph.recover {f : α} (h : Graph E G B D) (g : Box E G e f)
    (w : Weak E (zone E G (B \ (E e ∪ E f))) d) : Weak E G d := by
  obtain ⟨i,j,r,k⟩ := g
  have m : e ∈ zone E G B := by rw [h.ground]; exact i
  have n : f ∈ zone E G B := by rw [h.ground]; exact j
  have q := short_path m n (h.pairs _ i) (h.live _ j) r
    (fun z t => k z (zone_sub _ _ _ t)) w
  rwa [h.ground] at q

/-- Theorem 1. This version permits an overestimate Z of the set of
branch vertices on odd cycles, with the hypotheses applied to Z. -/
theorem theorem_one (h : Graph E G B D) (z' : Branches E G D Z)
    (v : Admissible E G Z) : Weak E G (Z.card/4) := by
  induction G using Finset.strongInductionOn generalizing D Z with
  | _ G ih =>
    by_cases j : G.Nonempty
    · obtain ⟨e,g⟩ := j
      obtain ⟨x,_⟩ := h.live _ g
      let : Nonempty α := ⟨e⟩
      let : Nonempty β := ⟨x⟩
      by_cases k : Clean E G
      · exact clean_bound h z' k v
      unfold Clean at k
      push Not at k
      obtain ⟨p,q,d⟩ := k
      have sub := h.discard d
      obtain ⟨D',_,t,u⟩ := z'.restrict h sub.1
      have l := ih _ sub t u (v.restrict sub.1 inter_subset_left)
      exact h.recover d (l.mono (Nat.div_le_div_right (card_le_card inter_subset_left)))
    rw [not_nonempty_iff_eq_empty.mp j]
    exact empty_weak E _

end Sauer.Roots
