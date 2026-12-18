import RaizGraph

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {B I J X Y Z L : Finset β} {x y z u v : β} {e : α}

structure Valid (E : α → Finset β) (G : Finset α) (B D I : Finset β) : Prop where
  low : I ⊆ B \ D
  free : ∀ x ∈ I, ∀ y ∈ I, y ∉ near E G x

def served (E : α → Finset β) (G : Finset α) (D I : Finset β) : Finset β :=
  D.filter fun x => (marks E G I x).Nonempty

theorem mem_served :
    x ∈ served E G D I ↔ x ∈ D ∧ ∃ y ∈ near E G x, y ∈ I := by
  simp only [served,mem_filter,Finset.Nonempty,mem_marks]

structure Best (E : α → Finset β) (G : Finset α) (B D I : Finset β)
    : Prop extends Valid E G B D I where
  service : ∀ J, Valid E G B D J → ¬ served E G D I ⊂ served E G D J
  maximal : ∀ J, Valid E G B D J → ¬ I ⊂ J

theorem served_mono (s : I ⊆ J) : served E G D I ⊆ served E G D J := by
  intro x i
  obtain ⟨d,y,n,j⟩ := mem_served.mp i
  exact mem_served.mpr ⟨d,y,n,s j⟩

/-- A lexicographic maximum is sufficient. The proof uses only insertion
of a free light vertex and a single exchange of two light vertices. -/
theorem best_marks (E : α → Finset β) (G : Finset α) (B D : Finset β) :
    ∃ I, Best E G B D I := by
  classical
  let F := B.powerset.filter fun J => Valid E G B D J
  let w (J : Finset β) := (served E G D J).card
  have mem (J) : J ∈ F ↔ Valid E G B D J := by
    simp only [F,mem_filter,mem_powerset]
    exact ⟨And.right,fun a => ⟨a.low.trans sdiff_subset,a⟩⟩
  have emp : (∅ : Finset β) ∈ F :=
    (mem _).mpr ⟨empty_subset _,by simp⟩
  obtain ⟨K,k,t⟩ := F.exists_max_image w ⟨_,emp⟩
  let H := F.filter fun J => w J = w K
  have kH : K ∈ H := mem_filter.mpr ⟨k,rfl⟩
  obtain ⟨I,i,m⟩ := H.exists_max_image card ⟨_,kH⟩
  obtain ⟨f,e⟩ := mem_filter.mp i
  refine ⟨I,(mem I).mp f,?_,?_⟩
  · intro J j s
    have r := t J ((mem J).mpr j)
    exact (card_lt_card s).not_ge (r.trans_eq e.symm)
  intro J j s
  have r := (mem J).mpr j
  have d : w J = w K :=
    (t J r).antisymm (e.symm.trans_le (card_le_card (served_mono s.1)))
  exact (card_lt_card s).not_ge (m J (mem_filter.mpr ⟨r,d⟩))

theorem Valid.sub (a : Valid E G B D I) (s : J ⊆ I) : Valid E G B D J :=
  ⟨s.trans a.low,fun _ i _ j => a.free _ (s i) _ (s j)⟩

theorem Valid.add (a : Valid E G B D I) (xB : x ∈ B) (xD : x ∉ D)
    (h : ∀ y ∈ I, y ∉ near E G x) : Valid E G B D (insert x I) := by
  refine ⟨insert_subset (mem_sdiff.mpr ⟨xB,xD⟩) a.low,?_⟩
  intro u i v j g
  rcases mem_insert.mp i with rfl|b <;> rcases mem_insert.mp j with rfl|c
  · exact (mem_near.mp g).1 rfl
  · exact h _ c g
  · exact h _ b (near_symm g)
  exact a.free _ b _ c g

theorem Best.has_mark (a : Best E G B D I) (j : x ∈ B \ I) (d : x ∉ D) :
    (marks E G I x).Nonempty := by
  by_contra l
  obtain ⟨b,i⟩ := mem_sdiff.mp j
  have k := a.toValid.add b d (fun _ z w => l ⟨_,mem_marks.mpr ⟨w,z⟩⟩)
  exact a.maximal _ k ⟨subset_insert _ _,fun h => i (h (mem_insert_self _ _))⟩

end Sauer.Roots
