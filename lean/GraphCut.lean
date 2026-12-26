/-
Converse to GraphWalk. A VC-one family containing zero induces laminar
events. A short set of blocked coordinates, or a balanced cut across
which no member can extend, forces the claimed bound on the other side.
-/
import .GraphWalk
import .Rank
noncomputable theory
namespace ds
namespace gw
local attribute [instance, priority 10] classical.prop_decidable

variables {A B : word → Prop} {n i j b m p q : ℕ} {l u v s t : list ℕ}

def places : ℕ → list ℕ
| 0 := []
| (n+1) := n :: places n

lemma mem_places : i ∈ places n ↔ i < n :=
begin
  induction n with n ih,
  { exact ⟨λ h,false.elim h,λ h,false.elim (nat.not_lt_zero _ h)⟩ },
  rw [places,list.mem_cons_iff,ih],
  exact ⟨λ h,h.elim (λ e,e.symm ▸ nat.lt_succ_self n)
      (λ a,nat.lt_trans a (nat.lt_succ_self _)),
    λ h,or.swap (lt_or_eq_of_le (nat.le_of_lt_succ h))⟩
end

lemma places_simple (n : ℕ) : simple (places n) :=
begin
  induction n with n ih, { exact trivial },
  exact ⟨λ h,(lt_irrefl n) (mem_places.1 h),ih⟩
end

lemma places_len (n : ℕ) : (places n).length = n :=
begin
  induction n with n ih, { refl }, exact congr_arg nat.succ ih
end

def mask (l : list ℕ) : word := λ i, if i ∈ l then tt else ff

lemma mask_mem : mask l i = tt ↔ i ∈ l :=
begin
  unfold mask, by_cases h : i ∈ l,
  { rw if_pos h, exact ⟨λ _,h,λ _,rfl⟩ },
  { rw if_neg h, exact ⟨λ e,false.elim (by cases e),λ e,false.elim (h e)⟩ }
end

lemma mask_len (l : list ℕ) (n : ℕ) :
    wt (mask l) n = number (places n) (λ i,i ∈ l) :=
begin
  unfold number, induction n with n ih, { refl },
  rw [wt,places,keep,ih], by_cases h : n ∈ l,
  { simp [h,mask_mem.2 h] },
  { simp [h,mt mask_mem.1 h] }
end

def fits (l : list ℕ) (n : ℕ) := ∀ i ∈ l, i < n
def realizes (H : word → Prop) (l : list ℕ) :=
  ∀ c : word, ∃ x : word, H x ∧ ∀ i ∈ l, x i = c i

lemma cap (g : bound n A b) (h : simple l) (f : fits l n) (r : realizes A l) :
    l.length ≤ b :=
begin
  have high : l.length ≤ wt (mask l) n,
  { rw mask_len, exact h.le (λ i e,kept.2 ⟨mem_places.2 (f i e),e⟩) },
  apply le_trans high, apply g, intro c,
  cases r c with x hx, exact ⟨x,hx.1,λ i t a,hx.2 i (mask_mem.1 a)⟩
end

def below (A : word → Prop) (i j : ℕ) :=
  ∀ x : word, A x → x i = tt → x j = tt

lemma breach (h : ¬ below A i j) :
    ∃ x, A x ∧ x i = tt ∧ x j = ff :=
begin
  by_contra ng, apply h, intros x a t,
  cases e : x j,
  { exact false.elim (ng ⟨x,a,t,e⟩) },
  { refl }
end

lemma laminar (g : bound n A 1) (u : onto n A B)
    (hi : i < n) (hj : j < n) (x : word) (a : A x)
    (ei : x i = tt) (ej : x j = tt) : below A i j ∨ below A j i :=
begin
  by_contra ng,
  have ne : i ≠ j := λ h,ng (or.inl (λ y _ e,h ▸ e)),
  cases breach (λ t,ng (or.inl t)) with y hy,
  cases breach (λ t,ng (or.inr t)) with z hz,
  cases u zero with w hw, cases hw with r hr,
  have nop : ∀ k, k < n → w k = ff,
  { intros k hk, cases ek : w k,
    { refl },
    { have p := (hr.2.2 k hk).2 (or.inl ek), cases p } },
  have sm : simple [i,j] := by simp [simple,ne],
  have fit : fits [i,j] n,
  { intros k hk, cases hk with e hk, { subst k, exact hi },
    cases hk with e hk, { subst k, exact hj }, { cases hk } },
  have pair : realizes A [i,j],
  { intro c,
    have make : ∀ t, A t → t i = c i → t j = c j → ∃ t, A t ∧ ∀ k ∈ [i,j], t k = c k,
    { intros t p e f, refine ⟨t,p,_⟩,
      intros k hk, cases hk with d hk, { subst k, exact e },
      cases hk with d hk, { subst k, exact f }, { cases hk } },
    cases ci : c i; cases cj : c j,
    { exact make w hr.1 ((nop i hi).trans ci.symm) ((nop j hj).trans cj.symm) },
    { exact make z hz.1 (hz.2.2.trans ci.symm) (hz.2.1.trans cj.symm) },
    { exact make y hy.1 (hy.2.1.trans ci.symm) (hy.2.2.trans cj.symm) },
    { exact make x a (ei.trans ci.symm) (ej.trans cj.symm) } },
  exact nat.not_succ_le_self 1 (cap g sm fit pair)
end

def sub (u l : list ℕ) := ∀ i ∈ u, i ∈ l

def sep (A : word → Prop) (u v : list ℕ) :=
  ∀ i ∈ u, ∀ j ∈ v, i ≠ j ∧ ∀ x : word, A x → x i = tt → x j = tt → false

def cut (A : word → Prop) (l : list ℕ) (p q : ℕ) :=
  ∃ u v, simple u ∧ sub u l ∧ u.length = p ∧
         simple v ∧ sub v l ∧ v.length = q ∧ sep A u v

lemma cut.symm (h : cut A l p q) : cut A l q p :=
begin
  cases h with u h, cases h with v h,
  refine ⟨v,u,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.1,h.2.1,h.2.2.1,_⟩,
  intros i hi j hj, cases h.2.2.2.2.2.2 j hj i hi with a c,
  exact ⟨ne.symm a, λ x hx ei ej,c x hx ej ei⟩
end

lemma cut.join (eu : simple u) (cu : sub u l) (cv : sub v l) (d : sep A u v)
    (h : cut A v p q) : cut A l (u.length + p) q :=
begin
  cases h with s h, cases h with t h,
  cases h with es h, cases h with cs h, cases h with ps h,
  cases h with et h, cases h with ct h, cases h with pt st,
  refine ⟨u++s,t,eu.append es (λ i a c,(d i a i (cs i c)).1 rfl),_,_,
             et,λ i a,cv i (ct i a),pt,_⟩,
  { intros i a, exact (list.mem_append.1 a).elim (cu i) (λ e,cv i (cs i e)) },
  { rw [list.length_append,ps] },
  { intros i a j b, exact (list.mem_append.1 a).elim
      (λ e,d i e j (ct j b)) (λ e,st i e j b) }
end

def divided (A : word → Prop) (l : list ℕ) :=
  ∀ p q, p+q=l.length → cut A l p q

lemma take_block (eu : simple u) (cu : sub u l) (cv : sub v l) (d : sep A u v)
    (h : divided A v) (e : u.length + v.length = l.length)
    (sum : p + q = l.length) (big : u.length ≤ p) : cut A l p q :=
begin
  cases nat.le.dest big with k hk,
  rw ←hk at sum,
  have eq := nat.add_left_cancel ((nat.add_assoc _ _ _).symm.trans (sum.trans e.symm)),
  rw ←hk, exact cut.join eu cu cv d (h _ _ eq)
end

lemma divide_block (eu : simple u) (cu : sub u l) (cv : sub v l) (d : sep A u v)
    (h : divided A v) (e : u.length + v.length = l.length)
    (num : u.length = m+1) (small : m+m < l.length) : divided A l :=
begin
  intros p q sum, by_cases a : u.length ≤ p,
  { exact take_block eu cu cv d h e sum a },
  have g : u.length ≤ q,
  { by_contra ng,
    rw num at a ng, rw ←sum at small,
    exact (not_le_of_gt small) (nat.add_le_add (le_of_not_gt a) (le_of_not_gt ng)) },
  exact (take_block eu cu cv d h e ((nat.add_comm q p).trans sum) g).symm
end

def blocked (A : word → Prop) (s l : list ℕ) :=
  ∀ i ∈ s, ∀ x : word, A x → x i = tt → ∃ j, j ∈ l ∧ j ∉ s ∧ x j = tt

lemma blocked.real (d : blocked A s l) (f : fits l n) (cs : sub s l) (h : onto n A B) :
    realizes B s :=
begin
  intro c, let w : word := λ i, if i ∈ s then c i else ff,
  cases h w with x z, cases z with y g,
  refine ⟨y,g.2.1,_⟩, intros i t,
  have no : x i ≠ tt,
  { intro ei, cases d i t x g.1 ei with j a,
    have b := (g.2.2 j (f j a.1)).2 (or.inl a.2.2),
    have e : w j = ff := if_neg a.2.1,
    rw e at b, cases b },
  have eq : w i = c i := if_pos t,
  have a := g.2.2 i (f i (cs i t)), rw eq at a,
  cases ci : c i,
  { cases ej : y i,
    { refl },
    { have p := a.2 (or.inr ej), rw ci at p, cases p } },
  { exact or.resolve_left (a.1 ci) no }
end

lemma sep.either (d : sep A u v) (fu : fits u n) (fv : fits v n)
    (h : onto n A B) : realizes B u ∨ realizes B v :=
begin
  by_contra ng,
  have miss : ∀ s, ¬realizes B s → ∃ c : word, ¬∃ x, B x ∧ ∀ i ∈ s, x i = c i,
  { intros s no, by_contra all, apply no, intro c,
    by_contra a, exact all ⟨c,a⟩ },
  cases miss u (λ e,ng (or.inl e)) with a ha,
  cases miss v (λ e,ng (or.inr e)) with b hb,
  let w : word := λ i, if i ∈ u then a i else b i,
  cases h w with x z, cases z with y g,
  have agree : ∀ i, i < n → x i ≠ tt → y i = w i,
  { intros i t e, have eq := g.2.2 i t,
    cases ci : w i,
    { cases ej : y i, { refl },
      { have p := eq.2 (or.inr ej),rw ci at p, cases p } },
    { exact or.resolve_left (eq.1 ci) e } },
  apply ha, refine ⟨y,g.2.1,_⟩, intros i t,
  apply eq.trans _ (show w i = a i, from if_pos t),
  apply agree i (fu i t), intro ei,
  apply hb, refine ⟨y,g.2.1,_⟩, intros j r,
  cases d i t j r with ne dis,
  exact (agree j (fv j r) (dis x g.1 ei)).trans
    (show w j = b j, from if_neg (λ p,(d j p j r).1 rfl))
end

lemma below.trans (a : below A i j) {k : ℕ} (b : below A j k) : below A i k :=
  λ x h t,b x h (a x h t)

/-- Pick a largest event among the positions hit by the given word. -/
lemma root (ga : bound n A 1) (h : onto n A B) (x : word) (ha : A x)
    (hi : i < n) (ei : x i = tt) (f : fits l n) :
    ∃ r, (r = i ∨ r ∈ l) ∧ x r = tt ∧ below A i r ∧
                   ∀ j ∈ l, x j = tt → below A j r :=
begin
  induction l with j l ih,
  { exact ⟨i,or.inl rfl,ei,λ x a e,e,λ j t,false.elim t⟩ },
  cases ih (λ k e,f k (or.inr e)) with r w,
  have ri : r=i ∨ r ∈ j :: l := w.1.imp_right or.inr,
  have hr : r<n := ri.elim (λ e,e.symm ▸ hi) (f r),
  by_cases a : x j = tt → below A j r,
  { refine ⟨r,ri,w.2.1,w.2.2.1,_⟩,
    intros k d, cases d with e d, { subst k, exact a }, { exact w.2.2.2 k d } },
  have ej : x j = tt := by by_contra ng; exact a (λ v,false.elim (ng v)),
  have d := (laminar ga h (f j (or.inl rfl)) hr x ha ej w.2.1).resolve_left (λ v,a (λ _,v)),
  refine ⟨j,or.inr (or.inl rfl),ej,w.2.2.1.trans d,_⟩,
  intros k e v, cases e with e e,
  { subst k, exact λ y b u,u },
  { exact (w.2.2.2 k e v).trans d }
end

lemma remove_length (e : simple l) (a : i ∈ l) :
    (keep (λ j,j ≠ i) l).length + 1 = l.length :=
begin
  let t := keep (λ j,j ≠ i) l,
  have s : simple (i :: t) :=
    ⟨λ h,(kept.1 h).2 rfl,e.keep _⟩,
  change (i::t).length = l.length, apply le_antisymm,
  { apply s.le, intros j b, cases b with b b,
    { subst j, exact a }, { exact (kept.1 b).1 } },
  { apply e.le, intros j b, by_cases v : j=i,
    { exact or.inl v }, { exact or.inr (kept.2 ⟨b,v⟩) } }
end

lemma isolated (e : simple l) (a : ∀ i ∈ l, ∀ j ∈ l, i ≠ j →
    ∀ x : word, A x → x i = tt → x j = tt → false) : divided A l :=
begin
  intros p q sum,
  have hl : p ≤ l.length := by rw ←sum; exact nat.le_add_right _ _,
  cases rank.split_list e hl with u g, cases g with v g,
  have eu : sub u l := λ i t, (g.1.symm ▸ list.mem_append.2 (or.inl t) : i ∈ l),
  have ev : sub v l := λ i t, (g.1.symm ▸ list.mem_append.2 (or.inr t) : i ∈ l),
  refine ⟨u,v,g.2.2.1,eu,g.2.1,g.2.2.2.1,ev,_,_⟩,
  { rw [g.1,list.length_append,g.2.1] at sum, exact nat.add_left_cancel sum.symm },
  { intros i s j t, have ne : i ≠ j := λ h,g.2.2.2.2 i s (h.symm ▸ t),
    exact ⟨ne,a i (eu i s) j (ev j t) ne⟩ }
end

lemma large (a : ¬ divided A l) (e : simple l) :
    ∃ i j, i ∈ l ∧ j ∈ l ∧ i ≠ j ∧ ∃ x : word, A x ∧ x i = tt ∧ x j = tt :=
begin
  by_contra ng, apply a, apply isolated e,
  intros i hi j hj ne x ha ei ej,
  exact ng ⟨i,j,hi,hj,ne,x,ha,ei,ej⟩
end

/-- A nontrivial component consists of all positions whose events are
contained in the chosen root. The root is reserved, all others blocked. -/
lemma component (ga : bound n A 1) (h : onto n A B) (e : simple l)
    (f : fits l n) (bad : ¬ divided A l) :
    ∃ u v t, simple u ∧ sub u l ∧ simple v ∧ sub v l ∧
      sep A u v ∧ u.length + v.length = l.length ∧
      simple t ∧ sub t u ∧ 0 < t.length ∧ t.length + 1 = u.length ∧ blocked A t u :=
begin
  cases large bad e with i g, cases g with j g,
  cases g.2.2.2 with x a,
  cases root ga h x a.1 (f i g.1) a.2.1 f with r d,
  have er : r ∈ l := d.1.elim (λ z,z.symm ▸ g.1) id,
  let c := λ k,below A k r,
  let u := keep c l, let v := keep (λ k,¬c k) l,
  let t := keep (λ k,k ≠ r) u,
  have eu : simple u := e.keep c,
  have ru : r ∈ u := kept.2 ⟨er,λ y a h,h⟩,
  have rsmall := remove_length eu ru,
  refine ⟨u,v,t,eu,λ k b,(kept.1 b).1,e.keep _,λ k b,(kept.1 b).1,_,
                  total_split l c,eu.keep _,λ k b,(kept.1 b).1,_,rsmall,_⟩,
  { intros k b w m, cases kept.1 b with kl kb, cases kept.1 m with wl wb,
    split,
    { intro z, subst k, exact wb kb },
    { intros y ya ky wy, have ry := kb y ya ky,
      cases laminar ga h (f w wl) (f r er) y ya wy ry with left right,
      { exact wb left },
      { exact wb (d.2.2.2 w wl (right x a.1 d.2.1)) } } },
  { have ie : i ∈ u := kept.2 ⟨g.1,d.2.2.1⟩,
    have je : j ∈ u := kept.2 ⟨g.2.1,d.2.2.2 j g.2.1 a.2.2⟩,
    have pair : simple [i,j] := by simp [simple,g.2.2.1],
    have card : 2 ≤ u.length,
    { apply pair.le, intros k b, cases b with z b, { subst k, exact ie },
      cases b with z b, { subst k, exact je }, { cases b } },
    rw ←rsmall at card, exact nat.le_of_succ_le_succ card },
  { intros k b y ya ky,
    exact ⟨r,ru,λ z,(kept.1 z).2 rfl,(kept.1 (kept.1 b).1).2 y ya ky⟩ }
end

lemma merge (d : sep A u v) (cu : sub u l) (cv : sub v l) (cs : sub s u) (ct : sub t v)
    (a : blocked A s u) (b : blocked A t v) : blocked A (s++t) l :=
begin
  intros i hi x ha ei,
  cases list.mem_append.1 hi with h h,
  { cases a i h x ha ei with j hj,
    refine ⟨j,cu j hj.1,_,hj.2.2⟩, intro e,
    exact (list.mem_append.1 e).elim hj.2.1 (λ z,(d j hj.1 j (ct j z)).1 rfl) },
  { cases b i h x ha ei with j hj,
    refine ⟨j,cv j hj.1,_,hj.2.2⟩, intro e,
    exact (list.mem_append.1 e).elim (λ z,(d j (cs j z) j hj.1).1 rfl) hj.2.1 }
end

lemma threshold {w k d t : ℕ} (a : 0 < k) (c : k+1=w) (ll : w+t=n)
    (high : (k+d)+(k+d) < n) : k+k < n ∧ d+d<t :=
begin
  have sm : (k+k)+(d+d)<n,
  { rw [nat.add_assoc k k,nat.add_left_comm k d,←nat.add_assoc k d], exact high },
  have lo : w ≤ k+k := by rw ←c;exact nat.add_le_add_left a _,
  refine ⟨lt_of_le_of_lt (nat.le_add_right _ _) sm,_⟩,
  rw ←ll at sm, exact nat.lt_of_add_lt_add_left (lt_of_le_of_lt (nat.add_le_add_right lo _) sm)
end

lemma alternative (ga : bound n A 1) (h : onto n A B) (e : simple l) (f : fits l n) :
    ∃ s, simple s ∧ sub s l ∧ blocked A s l ∧
                  (s.length + s.length < l.length → divided A l) :=
begin
  have aux : ∀ k, ∀ z : list ℕ, z.length = k → simple z → fits z n →
    ∃ s, simple s ∧ sub s z ∧ blocked A s z ∧
                  (s.length + s.length < z.length → divided A z),
  { intro k, induction k using nat.strong_induction_on with k ih,
    intros z size ez fz,
    by_cases ok : divided A z,
    { exact ⟨[],trivial,λ i t,false.elim t,λ i t,false.elim t,λ _,ok⟩ },
    cases component ga h ez fz ok with u hu,
    cases hu with v hv, cases hv with t c,
    cases c with eu c, cases c with cu c, cases c with ev c,
    cases c with cv c, cases c with d c, cases c with eq c,
    cases c with et c, cases c with ct c, cases c with non c,
    cases c with len bt,
    have less : v.length < k,
    { rw [←size,←eq,←len,nat.add_comm _ v.length,nat.add_succ],
      exact nat.succ_le_succ (nat.le_add_right _ _) },
    cases ih v.length less v rfl ev (λ i b,fz i (cv i b)) with s es,
    cases es with ss es, cases es with cs es, cases es with bs div,
    refine ⟨t++s, et.append ss (λ i a b,(d i (ct i a) i (cs i b)).1 rfl),
                 _,merge d cu cv ct cs bt bs,_⟩,
    { intros i a, exact (list.mem_append.1 a).elim (λ e,cu i (ct i e)) (λ e,cv i (cs i e)) },
    { rw list.length_append, intro less,
      cases threshold non len eq less with small small',
      exact divide_block eu cu cv d (div small') eq len.symm small } },
  exact aux _ _ rfl e f
end

lemma upper (ga : bound n A 1) (gb : bound n B b) (h : onto n A B) :
    n ≤ b+b+1 :=
begin
  by_contra ng,
  have top : (b+1)+(b+1) ≤ n,
  { rw [nat.add_succ,nat.succ_add], exact lt_of_not_ge ng },
  have f : fits (places n) n := λ i a,mem_places.1 a,
  cases alternative ga h (places_simple n) f with s z,
  have lo := cap gb z.1 (show fits s n,from λ i a,f i (z.2.1 i a))
    (z.2.2.1.real f z.2.1 h),
  have small : s.length+s.length < (places n).length,
  { rw places_len, exact lt_of_le_of_lt (nat.add_le_add lo lo)
       (nat.lt_trans (nat.lt_succ_self _) (lt_of_not_ge ng)) },
  cases nat.le.dest top with k eq,
  have sum : (b+1)+(b+1+k) = (places n).length :=
    by rw [←nat.add_assoc,eq,places_len],
  cases z.2.2.2 small _ _ sum with u a, cases a with v a,
  cases a with eu a, cases a with cu a, cases a with lu a,
  cases a with ev a, cases a with cv a, cases a with lv d,
  have fu : fits u n := λ i c,f i (cu i c),
  have fv : fits v n := λ i c,f i (cv i c),
  cases d.either fu fv h with a a,
  { have z := cap gb eu fu a, rw lu at z, exact nat.not_succ_le_self _ z },
  { have z := cap gb ev fv a, rw lv at z,
    exact nat.not_succ_le_self _ (nat.le_trans (nat.le_add_right _ _) z) }
end

def possible (b n : ℕ) :=
  ∃ A B : word → Prop, bound n A 1 ∧ bound n B b ∧ onto n A B

end gw
open gw

/-- Exact maximum number of union-shattered positions at budgets 1,b. -/
theorem graph_pair (b : ℕ) :
    possible b (b+b+1) ∧ ∀ n, possible b n → n ≤ b+b+1 :=
begin
  refine ⟨graph_walk b,_⟩,
  intros n g, cases g with A g, cases g with B g,
  exact upper g.1 g.2.1 g.2.2
end

end ds
