import RaizShape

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


noncomputable def rows (E : α → Finset β) (G : Finset α) (D Z : Finset β) :
    Finset (Finset β) := by
  classical
  exact (corridors E G D Z).filter fun F => F.card = 2 → Shape E G D Z F

omit [DecidableEq α] in
theorem mem_rows : U ∈ rows E G D Z ↔
    U ∈ corridors E G D Z ∧ (U.card = 2 → Shape E G D Z U) := by
  classical
  exact mem_filter

omit [DecidableEq α] in
theorem Branches.row (a : Branches E G D Z) (k : C ⊆ D) (c : OddCycle E G C)
    (i : x ∈ C) (o : x ∉ Z) (j : y ∈ C) (v : y ∉ Z) (d : y ∈ near E G x) :
    ∃ U ∈ rows E G D Z, U ⊆ C ∧ 2 ≤ U.card := by
  let U := corridor E G D Z x
  have xi : x ∈ U := mem_corridor.mpr
    ⟨a.flexible k c i o,o,Together.refl _ _ _ _⟩
  have take (z) (l : z ∈ C) (m : z ∉ Z) (q : z ∈ near E G x) : z ∈ U :=
    mem_corridor.mpr ⟨a.flexible k c l m,m,a.link (k i) o (k l) m q⟩
  have yi := take _ j v d
  have large : 2 ≤ U.card := one_lt_card.mpr ⟨_,yi,_,xi,(mem_near.mp d).1⟩
  have e : U ∈ corridors E G D Z := mem_corridors.mpr ⟨⟨x,k i,rfl⟩,large⟩
  have sub : U ⊆ C := fun _ g => ((mem_corridor.mp g).2.2 _ k c).mp i
  refine ⟨U,mem_rows.mpr ⟨e,?_⟩,sub,large⟩
  intro size w a' z b' n
  have adj : z ∈ near E G w := by
    have eq := two_only size.le xi yi (mem_near.mp d).1.symm
    rw [eq] at a' b'
    rcases mem_insert.mp a' with rfl|u
    · rw [mem_singleton.mp ((mem_insert.mp b').resolve_left n.symm)]
      exact d
    rw [mem_singleton.mp u] at n ⊢
    rw [(mem_insert.mp b').resolve_right (fun k => n (mem_singleton.mp k).symm)]
    exact near_symm d
  exact ⟨adj,a.terminal k c e sub size a' b' n adj⟩

omit [DecidableEq α] in
theorem rows_sub : rows E G D Z ⊆ corridors E G D Z := fun _ j => (mem_rows.mp j).1

omit [DecidableEq α] in
theorem rows_disjoint (k : U ∈ rows E G D Z) : Disjoint U Z := by
  obtain ⟨⟨x,_,rfl⟩,_⟩ := mem_corridors.mp (rows_sub k)
  exact disjoint_left.mpr fun _ j => (mem_corridor.mp j).2.1

omit [DecidableEq α] in
theorem rows_scheme (E : α → Finset β) (G : Finset α) (D Z : Finset β) :
    Scheme E G D Z (rows E G D Z) :=
  ⟨(corridor_groups _ _ _ _).sub rows_sub,fun _ i => corridor_sub (rows_sub i),
    fun _ i => (mem_rows.mp i).2,fun _ i _ => rows_disjoint i⟩

omit [DecidableEq α] in
theorem extra_scheme (xD : x ∈ flex E G D) (xZ : x ∈ Z) :
    Scheme E G D Z (insert {x} (rows E G D Z)) := by
  obtain ⟨g,i⟩ := add_singleton xD xZ
  have sub : insert {x} (rows E G D Z) ⊆ insert {x} (corridors E G D Z) :=
    insert_subset_insert _ rows_sub
  have e (F) (j : F ∈ insert {x} (rows E G D Z)) (m : F.card = 2) : F ∈ rows E G D Z :=
    (mem_insert.mp j).resolve_left (fun v => by simp [v] at m)
  exact ⟨g.sub sub,fun _ j => i _ (sub j),fun _ j m => (mem_rows.mp (e _ j m)).2 m,
    fun _ j m => rows_disjoint (e _ j m)⟩

end Sauer.Roots
