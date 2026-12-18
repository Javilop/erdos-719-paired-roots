import RaizMates

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

/-- Opposite-direction use of exempt rows. In the first direction pay for W.
In the reverse direction add the entire matching Q in W and exempt it. -/
theorem shared (h : Routed E G A U V) (k : Routed E G A V U)
    (q : Q ⊆ zone E G U) (i : Q ⊆ zone E G W) (m : Match E Q) (l : Live E Q)
    (r : Strong E (zone E G (U \ W)) d) (s : Strong E (zone E G V \ Q) t) :
    Weak E G ((W.card - Q.card + d + t)/2) := by
  obtain ⟨P,p,a,C,c,u⟩ := r
  obtain ⟨N,n,b,D,e,v⟩ := s
  by_cases order : W.card + C.card ≤ N.card + (W.card - Q.card + d + t)/2
  · have g := pay_cross c
    exact h.use (n.trans sdiff_subset) b (g.sub sdiff_subset)
      ((card_union_le W C).trans order)
  have f := clear_drop i p
  have dis := apart l f
  have cp : Pays E (zone E G V \ (Q ∪ P)) D := by
    refine e.sub ?_
    intro x g
    obtain ⟨xv,xq⟩ := mem_sdiff.mp g
    exact mem_sdiff.mpr ⟨xv,fun j => xq (mem_union_left _ j)⟩
  apply k.use (union_subset q (p.trans (zone_mono sdiff_subset))) (m.glue a f) cp
  rw [card_union_of_disjoint dis]
  omega

variable {e : α}

omit [DecidableEq α] [DecidableEq β] in
theorem single_row (E : α → Finset β) (e : α) : Match E {e} := by
  intro x i y j _ _ _
  exact (mem_singleton.mp i).trans (mem_singleton.mp j).symm

/-- Section 11 when both branch vertices are present in U.
Exempting their edge in V pays for the second orientation. -/
theorem adjacent (h : Routed E G A U V) (k : Routed E G A V U)
    (eu : e ∈ zone E G U) (size : (E e).card = 2)
    (r : Strong E (zone E G (U \ E e)) 0)
    (s : Strong E (zone E G V \ {e}) 0) :
    Weak E G 0 := by
  have eg := (mem_filter.mp eu).1
  have w : e ∈ zone E G (E e) := mem_filter.mpr ⟨eg,Subset.rfl⟩
  have live : Live E {e} := by
    intro x i
    rw [mem_singleton.mp i]
    exact card_pos.mp (by omega)
  simpa [size] using shared h k (singleton_subset_iff.mpr eu)
    (singleton_subset_iff.mpr w) (single_row E e) live r s

/-- Section 11 with one protected endpoint.
The entire V system has a paid matching with no excess. -/
theorem adjacent_protected (h : Routed E G A U V) (k : Routed E G A V U)
    (live : Live E G) (eg : e ∈ G) (size : (E e).card = 2)
    (r : Strong E (zone E G (U \ E e)) 0)
    (s : Strong E (zone E G V) 0) :
    Weak E G 0 := by
  have w : e ∈ zone E G (E e) := mem_filter.mpr ⟨eg,Subset.rfl⟩
  have st := restore live (singleton_subset_iff.mpr w) (single_row E e) r
  simpa [size] using cross_allowance h k st s

end Sauer.Roots
