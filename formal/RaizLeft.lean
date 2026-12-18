import RaizSaved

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

variable {c : β}
local notation "leftSide" => roots (marks E G I) (B \ I) r (opposite p)
local notation "rightSide" => roots (marks E G I) (B \ I) r p

omit [DecidableEq α] in
/-- The order on the left first peels every protected high vertex, then
the saved centres. The other centres are charged only when required. -/
theorem Plan.left (sch : Scheme E G D Z K) (sub : rows E G D Z ⊆ K)
    (w : Layout E G B D I r a s) (b : Best E G B D I) (h : Graph E G B D)
    (l : Selection (marks E G I) (B \ I) r) (z' : Branches E G D Z)
    (u : W ⊆ Z) (sp : Sparse E G (Z \ W))
    (rr : ∀ i ∈ T, Ray E G D Z I K i (f i)) (d : T.image f ⊆ W ∨ Z ⊆ W ∪ T.image f)
    (q : Plan (tickets E G D I) K a s T (T.filter fun i => f i ∈ W) p) :
    Strong E (zone E G (leftSide \ W)) 0 := by
  let R := leftSide
  let P' := peeled E G R D
  have high : P' ⊆ D := fun _ j => (mem_peeled.mp j).1
  have all (x) (i : x ∈ P') := (mem_peeled.mp i).2.drop (u.trans z'.inside)
  apply peel high all
  have inZ : T.image f ⊆ Z := by
    intro x j
    obtain ⟨i,m,rfl⟩ := mem_image.mp j
    exact (rr i m).center
  have saved (x) (t : x ∈ T.image f) : Protected E G ((R \ W) \ P') Z x := by
    obtain ⟨i,m,rfl⟩ := mem_image.mp t
    by_cases v : f i ∈ W
    · exact fun g => ((mem_sdiff.mp (mem_sdiff.mp g).1).2 v).elim
    exact (rr _ m).saved sch w b h l u q m (fun g => v (mem_filter.mp g).2)
  apply protected_bipartite inZ saved
  apply h.bipartite
  intro C g odd
  have r : C ⊆ R := ((g.trans sdiff_subset).trans sdiff_subset).trans sdiff_subset
  have hi := b.high_cycle h (r.trans (l.inside _)) odd
  have out (x) (j : x ∈ C) := (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp (g j)).1).1).2
  obtain ⟨x,ix,y,jy,vx,vy,adj⟩ := sp.consecutive h odd
  obtain ⟨F,j,m,n⟩ := z'.row hi odd ix
    (fun t => vx (mem_sdiff.mpr ⟨t,out _ ix⟩)) jy
    (fun t => vy (mem_sdiff.mpr ⟨t,out _ jy⟩)) adj
  rcases q.neg _ (sub j) (n.trans (tickets_size I (sch.active _ (sub j)))) with
    ⟨i,t,v⟩|⟨size,either⟩
  · have pre := negative w (ticket (sch.active _ (sub j)) t) v
    exact (mem_sdiff.mp (mem_sdiff.mp (g (m (mem_tickets.mp t).1))).1).2 pre
  rcases either with ⟨i,t,a0,o⟩|⟨i,t,o⟩
  · exact out _ ((rr _ a0).required sch z' hi odd (sub j) m t) (mem_filter.mp o).2
  have all := d.resolve_left (fun k => o (mem_filter.mpr ⟨t,k (mem_image_of_mem _ t)⟩))
  obtain ⟨sz,_⟩ := tickets_pair (sch.active _ (sub j)) (sch.groups.live _ (sub j)) size
  have ex := sch.shape _ (sub j) sz
  obtain ⟨w1,w2,ne,eq⟩ := card_eq_two.mp sz
  have wi : w1 ∈ F := by simp [eq]
  have wj : w2 ∈ F := by simp [eq]
  obtain ⟨z,iz,e⟩ := (ex _ wi _ wj ne).2
  have zC := z'.through hi odd (m wi)
    (disjoint_left.mp (sch.inner _ (sub j) sz) wi) (show z ∈ near E G w1 ∩ D by simp [e])
  exact (mem_sdiff.mp (g zC)).2 ((mem_union.mp (all iz)).resolve_left (out _ zC))

end Sauer.Roots
