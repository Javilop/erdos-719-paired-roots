import RaizRight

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


/-- The extra edge inside Z can be exempted on the second side. -/
theorem one_edge_clean (h : Graph E G B D) (z' : Branches E G D Z)
    (cl : Clean E G) (g : e ∈ G) (u : E e ⊆ Z)
    (sp : Sparse E (G \ {e}) Z) (len : Z.card ≤ 3) : Weak E G 0 := by
  let : Nonempty α := ⟨e⟩
  let : Nonempty β := by obtain ⟨x,_⟩ := h.live e g; exact ⟨x⟩
  have t : (Z \ E e).card ≤ 1 := by
    rw [card_sdiff_of_subset u,h.pairs e g]
    omega
  by_cases k : ∃ t ∈ E e, t ∈ flex E G D
  · obtain ⟨x,m,v⟩ := k
    have rowsplus := extra_scheme v (u m)
    have sub := subset_insert ({x} : Finset β) (rows E G D Z)
    obtain ⟨J,c,run⟩ := rowsplus.views sub h z' cl
    obtain ⟨I,R,S,w⟩ := run _ u (small_sparse t) (pay_last c t)
    exact adjacent_protected w.route w.back h.live g (h.pairs e g) w.left
      (w.right_protected sub h z' (mem_insert_self _ _) (sparse_erase_end h sp m))
  obtain ⟨J,c,run⟩ := (rows_scheme E G D Z).views Subset.rfl h z' cl
  obtain ⟨I,R,S,w⟩ := run _ u (small_sparse t) (pay_last c t)
  have eu : e ∈ zone E G R :=
    mem_filter.mpr ⟨g,fun x j => w.rigid x (u j) (fun d => k ⟨x,j,d⟩)⟩
  exact adjacent w.route w.back eu (h.pairs e g) w.left
    (w.right_cut Subset.rfl h z' u sp)

omit [DecidableEq α] in
theorem Sparse.zone_empty (sp : Sparse E G Z) (h : Graph E G B D) : zone E G Z = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e i
  obtain ⟨g,u⟩ := mem_filter.mp i
  obtain ⟨x,j⟩ := h.live _ g
  obtain ⟨y,d,k⟩ := h.flip g j
  exact sp x (u j) y (u (by simp [k])) d

omit [DecidableEq α] in
theorem sparse_of_zone_empty (sp : zone E G Z = ∅) (h : Graph E G B D) :
    Sparse E G Z := by
  intro x i y j g
  obtain ⟨e,u,f⟩ := h.find g
  have v : e ∈ zone E G Z := mem_filter.mpr
    ⟨u,by rw [f]; exact insert_subset i (singleton_subset_iff.mpr j)⟩
  exact notMem_empty _ (sp ▸ v)

/-- Exact numerical form of the hypotheses on Z. -/
def Admissible (E : α → Finset β) (G : Finset α) (Z : Finset β) : Prop :=
  Sparse E G Z ∨ (Z.card ≤ 3 ∧ (zone E G Z).card ≤ 1)

theorem clean_bound [Nonempty α] [Nonempty β] (h : Graph E G B D)
    (z' : Branches E G D Z) (cl : Clean E G) (v : Admissible E G Z) :
    Weak E G (Z.card/4) := by
  rcases v with sp|⟨size,k⟩
  · exact sparse_clean h z' cl sp
  by_cases m : (zone E G Z).Nonempty
  · obtain ⟨e,i⟩ := m
    obtain ⟨g,u⟩ := mem_filter.mp i
    have emp : zone E (G \ {e}) Z = ∅ := by
      rw [zone_cut]
      exact eq_empty_iff_forall_notMem.mpr fun _ l => (mem_sdiff.mp l).2
        (mem_singleton.mpr (card_le_one_iff.mp k (mem_sdiff.mp l).1 i))
    have sp := sparse_of_zone_empty emp (h.sub sdiff_subset)
    exact (one_edge_clean h z' cl g u sp size).mono (Nat.zero_le _)
  exact sparse_clean h z' cl (sparse_of_zone_empty (not_nonempty_iff_eq_empty.mp m) h)

end Sauer.Roots
