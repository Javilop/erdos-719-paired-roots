import RaizPassages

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


/-- Reusing the same position in both orderings fixes its partner
and branch vertex before any failures are chosen. -/
structure Ray (E : α → Finset β) (G : Finset α) (D Z I : Finset β)
    (K : Finset (Finset β)) (i : β × β) (c : β) : Prop where
  low : i.2 ∉ D
  center : c ∈ Z
  pair : ∀ F ∈ K, i ∈ tickets E G D I F →
    (tickets E G D I F).card = 2 ∧
    ∀ y ∈ F, i.1 ≠ y → near E G i.1 ∩ D = {y,c}

omit [DecidableEq α] in
theorem Scheme.rays (sch : Scheme E G D Z K)
    (w : ∀ i ∈ T, i.2 ∉ D ∧ ∃ F ∈ K, i ∈ tickets E G D I F ∧
      (tickets E G D I F).card = 2) :
    ∃ f : β × β → β, ∀ i ∈ T, Ray E G D Z I K i (f i) := by
  classical
  have pick (i : β × β) : ∃ c, i ∈ T → Ray E G D Z I K i c := by
    by_cases h : i ∈ T
    · obtain ⟨low,F,l,m,v⟩ := w _ h
      have xi := (mem_tickets.mp m).1
      have size := (tickets_pair (sch.active _ l) (sch.groups.live _ l) v).1
      have n : ¬ F ⊆ {i.1} := fun a' => by
        have := card_le_card a'
        rw [size,card_singleton] at this
        omega
      obtain ⟨y,j,k⟩ := not_subset.mp n
      have ne : i.1 ≠ y := fun d => k (mem_singleton.mpr d.symm)
      obtain ⟨c,z,b⟩ := (sch.shape _ l size _ xi _ j ne).2
      refine ⟨c,fun _ => ⟨low,z,?_⟩⟩
      intro A g t
      have eq := sch.groups.separate _ g _ l _ (mem_tickets.mp t).1 xi
      subst A
      refine ⟨v,?_⟩
      intro u p d
      rw [two_only size.le xi j ne] at p
      rw [mem_singleton.mp ((mem_insert.mp p).resolve_left d.symm)]
      exact b
    exact ⟨i.1,fun v => (h v).elim⟩
  choose f g using pick
  exact ⟨_,g⟩

omit [DecidableEq α] in
theorem Scheme.witnesses (sch : Scheme E G D Z K) (w : Layout E G B D I r a s)
    (b : Best E G B D I) (h : Graph E G B D)
    (l : Selection (marks E G I) (B \ I) r) (clean : Clean E G) :
    ∃ T, ∃ f : β × β → β, (∀ i ∈ T, Ray E G D Z I K i (f i)) ∧
      ∀ L, ∃ p, Plan (tickets E G D I) K a s T L p := by
  obtain ⟨T,k,m⟩ := (sch.groups.tickets I sch.active).plans
    (w.twice b h sch.active) (sch.pivot w b h l clean)
  obtain ⟨f,n⟩ := sch.rays k
  exact ⟨_,_,n,m⟩

omit [DecidableEq α] in
theorem Best.unserved (b : Best E G B D I) (h : Graph E G B D)
    (l : Selection (marks E G I) (B \ I) r) (p : Finset β → Bool)
    (i : x ∈ D) (empty : marks E G I x = ∅) :
    x ∈ roots (marks E G I) (B \ I) r p := by
  have cut : {x} ∈ blocks (marks E G I) (B \ I) := by
    apply mem_blocks.mpr
    refine ⟨singleton_subset_iff.mpr (b.toValid.ready h i),by simp [empty],?_⟩
    intro W d
    have z := card_lt_card d
    rw [card_singleton] at z
    omega
  exact mem_image.mpr ⟨_,cut,mem_singleton.mp (l.here _ cut _)⟩

end Sauer.Roots
