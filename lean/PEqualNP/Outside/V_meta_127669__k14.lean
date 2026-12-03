import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127669__k14
open PEqualNP.CircuitLowerBounds
section
open List
abbrev B:=Bool
abbrev L:=List
abbrev LN:=L Nat
abbrev N3:=Nat×Nat×Nat
abbrev N4:=Nat×Nat×Nat×Nat
abbrev a3:=BitVec 64
abbrev a4:=Fin 64
abbrev G3 (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)
abbrev F2 (g:Gate):Prop:=G3 g/\g.inputs.length<=2
def a5:a3:=0
def a6:a3:=BitVec.allOnes 64
def a7 (a:a3):a3:= ~~~a
def a8 (d:Nat) (a b:a3):a3:=if d=0 then a&&&b else if d=1 then a|||b else if d=2 then a&&& ~~~b else ~~~a&&&b
def a9 (a:a3):Prop:=a≠a5/\a≠a6
def b1 (d:Nat):Nat:=if d=2 then 3 else if d=3 then 2 else d
def b2 {t} (s:B) (x:t) (l:L t):L t:=if s then x::l else l
theorem be {a b}:Nat.beq a b=true->a=b:=Nat.eq_of_beq_eq_true
theorem bf:(false=true)=False:=by decide
theorem ba {a b}:((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
theorem bo {a b}:((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
theorem bn {a}:((!a)=true)=(a=false):=Bool.not_eq_true' a
theorem bl {a b}:(Nat.blt a b=true)=(a<b):=Nat.blt_eq
theorem bz (i):(0:Nat).testBit i=false:=Nat.zero_testBit i
theorem gd {t} (l:L t) (i:Nat) (d:t):l.getD i d=l[i]?.getD d:=getD_eq_getElem?_getD
theorem eqb {a b:Nat} (h:∀ i,a.testBit i=b.testBit i):a=b:=Nat.eq_of_testBit_eq h
theorem mc {t} {a b:t} {l:L t}:a ∈ b::l↔a=b\/a ∈ l:=mem_cons
theorem mm {t u} {f:t->u} {l:L t} {b:u}:b ∈ l.map f↔∃ a ∈ l,f a=b:=mem_map
theorem ms {t} {a b:t}:a ∈ [b]↔a=b:=mem_singleton
theorem ma {t} {a:t} {s r:L t}:a ∈ s++r↔a ∈ s\/a ∈ r:=mem_append
theorem nc {t} {a:t} {l:L t}:(a::l).Nodup↔a ∉ l/\l.Nodup:=nodup_cons
theorem ae {t} {p:t->B} {l:L t}:l.all p=true↔∀ x ∈ l,p x=true:=all_eq_true
theorem an {t} {p:t->B} {l:L t}:l.any p=true↔∃ x ∈ l,p x=true:=any_eq_true
theorem m3m {t u} {f:t->u} {a:t} {l:L t} (h:a ∈ l):f a ∈ l.map f:=mem_map_of_mem h
theorem lc {t} (a:t) (l:L t):(a::l).length=l.length+1:=rfl
theorem mp {t u} (f:t->u) (a:t) (l:L t):(a::l).map f=f a::l.map f:=rfl
theorem bct {t} (a b:t):(bif true then a else b)=a:=rfl
theorem bcf {t} (a b:t):(bif false then a else b)=b:=rfl
theorem bta (a:B):(true&&a)=a:=Bool.true_and a
theorem bfa (a:B):(false&&a)=false:=Bool.false_and a
theorem bat (a:B):(a&&true)=a:=Bool.and_true a
theorem baf (a:B):(a&&false)=false:=Bool.and_false a
theorem bfo (a:B):(false||a)=a:=Bool.false_or a
theorem bof (a:B):(a||false)=a:=Bool.or_false a
theorem bnt:(!true)=false:=rfl
theorem bnf:(!false)=true:=rfl
theorem m2o (n:Nat):n%2=0\/n%2=1:=Nat.mod_two_eq_zero_or_one n
theorem pl {a b:Nat} (h:a<=b):2^a<=2^b:=Nat.pow_le_pow_right (by decide) h
theorem dt:decide True=true:=rfl
theorem df:decide False=false:=rfl
theorem it_ {t} (a b:t):(if True then a else b)=a:=ite_true a b
theorem if_ {t} (a b:t):(if False then a else b)=b:=ite_false a b
theorem cm {t} [BEq t] [LawfulBEq t] {l:L t} {a:t}:l.contains a=decide (a ∈ l):=by simp only [contains_eq_mem]
theorem bq {t} [BEq t] [LawfulBEq t] {a b:t}:(a==b)=true↔a=b:=beq_iff_eq
theorem a0s {s t:LN} (p:s.Perm t):s.sum=t.sum:=by
 induction p with | nil=>rfl | cons _ _ h=>simp only [sum_cons,h] | swap=>simp only [sum_cons];omega | trans _ _ a b=>exact a.trans b
theorem a0l {t} [BEq t] [LawfulBEq t]:∀ {s r:L t},s.Nodup->(∀ x ∈ s,x ∈ r)->s.length<=r.length
 | [],_,_,_=>Nat.zero_le _
 | x::_,r,d,u=>by
  obtain ⟨hx,nx⟩:=nc.mp d;have h1:=(perm_cons_erase (u x (.head _))).length_eq
  have h2:=a0l nx fun y h=>(mem_erase_of_ne fun e:y=x=>hx (e▸h)).mpr (u y (.tail _ h));simp only [lc] at h1 ⊢;omega
theorem a0 {t} [BEq t] [LawfulBEq t]:∀ {s r:L t},s.Nodup->s.length=r.length->(∀ x ∈ s,x ∈ r)->s.Perm r
 | [],[],_,_,_=>.nil
 | [],_::_,_,h,_=>by cases h
 | x::_,r,d,l,u=>by
  obtain ⟨hx,nx⟩:=nc.mp d;have p:=(perm_cons_erase (u x (.head _))).symm;have h:=p.length_eq
  exact (Perm.cons x (a0 nx (by simp only [lc] at l h;omega) fun y hy=>(mem_erase_of_ne fun e:y=x=>hx (e▸hy)).mpr (u y (.tail _ hy)))).trans p
theorem a2 {t u} {f:t->u}:∀ {l:L t},l.Nodup->(∀ x ∈ l,∀ y ∈ l,f x=f y->x=y)->(l.map f).Nodup
 | [],_,_=>.nil
 | x::_,d,j=>by
  obtain ⟨hx,nx⟩:=nc.mp d
  exact nc.mpr ⟨fun m=>by obtain ⟨y,h,e⟩:=mm.mp m;exact hx (j y (.tail _ h) x (.head _) e▸h),a2 nx fun a ha b hb=>j a (.tail _ ha) b (.tail _ hb)⟩
theorem a1 {t} [BEq t] [LawfulBEq t] {U:L t} {a b:t} (d:U.Nodup) (e:a≠b):
  let r:=(U.erase a).erase b
  (b2 (U.contains a) a (b2 (U.contains b) b r)).Perm U/\a ∉ r/\b ∉ r/\r.Nodup:=by
 intro r
 have pe:∀ (V:L t) (x:t),(b2 (V.contains x) x (V.erase x)).Perm V:=fun V x=>by
  cases h:V.contains x
  · rw [show b2 false x (V.erase x)=V.erase x from rfl,erase_of_not_mem (by simp only [cm,decide_eq_false_iff_not] at h;exact h)]
  · exact (perm_cons_erase (by simp only [cm,decide_eq_true_eq] at h;exact h)).symm
 have p:(b2 (U.contains b) b r).Perm (U.erase a):=(show U.contains b=(U.erase a).contains b by simp only [cm,mem_erase_of_ne e.symm])▸pe (U.erase a) b
 exact ⟨(by cases U.contains a;exact p;exact .cons a p:(b2 _ a _).Perm _).trans (pe U a),fun h=>d.not_mem_erase (mem_of_mem_erase h),(d.erase a).not_mem_erase,(d.erase a).erase b⟩
theorem b4 {d:Nat} (h:d<4):d=0\/d=1\/d=2\/d=3:=by omega
theorem b5 {d:Nat} (h:d<4) (a b:a3):a8 d a b=a8 (b1 d) b a:=by rcases b4 h with rfl | rfl | rfl | rfl<;>simp only [a8,b1,Nat.reduceEqDiff,if_,it_,BitVec.and_comm,BitVec.or_comm]
def b3 (T:a3):Nat->L a3->Prop
 | 0,S=>S.Perm [T]/\a9 T
 | k+1,S=>∃ (a b:a3) (r:L a3) (d:Nat) (ja jb:B),d<4/\(a::b::r).Perm S/\a9 a/\a9 b/\a≠b/\a8 d a b ∉ S/\a ∉ r/\b ∉ r/\r.Nodup/\b3 T k (a8 d a b::b2 ja a (b2 jb b r))
theorem b7 {T k S S'} (p:S.Perm S') (h:b3 T k S):b3 T k S':=by
 cases k with | zero=>exact ⟨p.symm.trans h.1,h.2⟩ | succ=>obtain ⟨a,b,r,d,u,v,hd,hp,ha,hb,e,f,x,y,n,tl⟩:=h;exact ⟨a,b,r,d,u,v,hd,hp.trans p,ha,hb,e,fun m=>f (p.mem_iff.mpr m),x,y,n,tl⟩
theorem b8 {T k S} (h:b3 T k S):S.Nodup:=by
 cases k with | zero=>exact h.1.nodup_iff.mpr (nc.mpr ⟨not_mem_nil,.nil⟩) | succ=>obtain ⟨_,_,_,_,_,_,_,p,_,_,e,_,x,y,n,_⟩:=h;exact p.nodup_iff.mp (nc.mpr ⟨fun m=>(mc.mp m).elim e x,nc.mpr ⟨y,n⟩⟩)
theorem h6 {t} {k:B} {x a:t} {xs} (h:x ∈ b2 k a xs):x=a\/x ∈ xs:=by cases k;exact .inr h;exact mc.mp h
theorem b9 {T k S} (h:b3 T k S):∀ x ∈ S,a9 x:=by
 induction k generalizing S with
 | zero=>intro x hx;rw [ms.mp (h.1.mem_iff.mp hx)];exact h.2
 | succ _ ih=>
  obtain ⟨_,_,_,_,u,v,_,p,ha,hb,_,_,_,_,_,tl⟩:=h;intro x hx
  rcases mc.mp (p.mem_iff.mpr hx) with rfl | hx;exact ha;rcases mc.mp hx with rfl | hx;exact hb
  exact ih tl x (.tail _ (by cases u<;>cases v<;>first | exact hx | exact .tail _ hx | exact .tail _ (.tail _ hx)))
theorem c0 {T k S} (h:b3 T k S):S.length<=k+1:=by
 induction k generalizing S with
 | zero=>rw [h.1.length_eq];exact Nat.le_refl 1
 | succ _ ih=>obtain ⟨_,_,_,_,u,v,_,p,_,_,_,_,_,_,_,tl⟩:=h;have h1:=ih tl;have h2:=p.length_eq;cases u<;>cases v<;>simp only [b2,bf,if_,it_,lc] at h1 h2 ⊢<;>omega
def c1 (i:a4) (a:a3):B:=a.getLsbD i.val
theorem c2 (i):c1 i a5=false:=bz _
theorem c3 (i):c1 i a6=true:=by simp only [c1,a6,BitVec.getLsbD_allOnes,i.isLt,dt]
theorem c4 (i) (a:a3):c1 i (a7 a)= !(c1 i a):=by simp only [c1,a7,BitVec.getLsbD_not,i.isLt,dt,bta]
theorem c5 (i d) (a b:a3):c1 i (a8 d a b)=(if d=0 then c1 i a&&c1 i b else if d=1 then c1 i a||c1 i b else if d=2 then c1 i a&& !(c1 i b) else !(c1 i a)&&c1 i b):=by
 unfold a8;split;exact BitVec.getLsbD_and ..;split;exact BitVec.getLsbD_or ..;split<;>simp only [c1,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,dt,bta]
theorem c6 {a b:a3} (h:∀ i,c1 i a=c1 i b):a=b:=BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def c7 (a:a3):a3:=if c1 0 a then a7 a else a
theorem d1 (a:a3):c7 (a7 a)=c7 a:=by cases h:c1 0 a<;>simp only [c7,c4,h,bnf,bnt,bf,it_,if_];exact BitVec.not_not
def d4 (d:B) (a b:a3):=if d then a|||b else a&&&b
theorem d5 (i) (d:B) (a b:a3):c1 i (d4 d a b)=(if d then c1 i a||c1 i b else c1 i a&&c1 i b):=by cases d;exact BitVec.getLsbD_and ..;exact BitVec.getLsbD_or ..
def d7 (w:L a3) (g:Gate):a3:=let xs:=g.inputs.map (w.getD · a5);match g.op with | .and=>xs.foldr (d4 false) a6 | .or=>xs.foldr (d4 true) a5 | .not=>a7 (xs.headD a5) | _=>a5
def d8:L Gate->L a3->L a3 | [],w=>w | g::gs,w=>d8 gs (w++[d7 w g])
def d9 (w:L a3) (v:a3):Prop:=v ∈ w\/¬a9 v
def e0 (w:L a3) (v:a3):Prop:=d9 w (c7 v)
def e1 (w:L a3) (z:a3):Prop:=∃ d a b,d<4/\a ∈ w/\b ∈ w/\a9 a/\a9 b/\a≠b/\z=a8 d a b
theorem e5 {w a b} (d:B) (ha:e0 w a) (hb:e0 w b):e0 w (d4 d a b)\/e1 w (c7 (d4 d a b)):=by
 obtain ⟨e,he,eq⟩:∃ e,e<4/\c7 (d4 d a b)=a8 e (c7 a) (c7 b):=⟨if d then (if c1 0 a then (if c1 0 b then 0 else 2) else (if c1 0 b then 3 else 1)) else (if c1 0 a then (if c1 0 b then 1 else 3) else (if c1 0 b then 2 else 0)),by cases d<;>cases c1 0 a<;>cases c1 0 b<;>decide,c6 fun i=>by cases d<;>cases h1:c1 0 a<;>cases h2:c1 0 b<;>simp only [c7,d5,h1,h2,c5,c4,bat,baf,bof,Bool.or_true,bf,it_,if_]<;>cases c1 i a<;>cases c1 i b<;>rfl⟩
 unfold e0 at ha hb ⊢;rw [eq]
 have n1:∀ x,c7 x≠a6:=fun x h=>by have h0:c1 0 (c7 x)=false:=(by cases h1:c1 0 x<;>simp only [c7,h1,bf,if_,it_,c4,bnt]);rw [h,c3] at h0;cases h0
 have x1:=n1 a;have y1:=n1 b;generalize c7 a=x at ha x1 ⊢;generalize c7 b=y at hb y1 ⊢
 have rz:d9 w a5:=.inr (·.1 rfl)
 have mk:∀ z,(∀ i,c1 i (a8 e x y)=c1 i z)->d9 w z->d9 w (a8 e x y):=fun z h u=>(c6 h).symm▸u
 by_cases h:x=y
 · subst y;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk x (fun i=>?_) ha;rw [c5];cases c1 i x<;>decide) | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i x<;>decide)
 by_cases x0:x=a5
 · subst x;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i y<;>decide) | (refine mk y (fun i=>?_) hb;rw [c5,c2];cases c1 i y<;>decide)
 by_cases y0:y=a5
 · subst y;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i x<;>decide) | (refine mk x (fun i=>?_) ha;rw [c5,c2];cases c1 i x<;>decide)
 exact .inr ⟨e,x,y,he,ha.resolve_right (· ⟨x0,x1⟩),hb.resolve_right (· ⟨y0,y1⟩),⟨x0,x1⟩,⟨y0,y1⟩,h,rfl⟩
theorem e6 {w} {v:a3} (h:v=a5\/v=a6):e0 w v:=.inr fun p=>by rcases h with rfl | rfl<;>exact p.1 (by decide)
def e8 (g:Gate):B:=match g.op with | .not=>true | _=>false
theorem f0 {T} {w:L a3} {z:a3} {k S c} (h:b3 T k S) (hz:d9 w z\/(c=1/\e1 w z)) (u:∀ a ∈ S,a ∈ w++[z]):∃ k' S',k'<=k+c/\b3 T k' S'/\∀ a ∈ S',a ∈ w:=by
 by_cases m:z ∈ S
 · by_cases hw:z ∈ w
   · exact ⟨k,S,by omega,h,fun a ha=>(ma.mp (u a ha)).elim id (ms.mp ·▸hw)⟩
   · rcases hz with r | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,e,rfl⟩
     · exact False.elim ((r.resolve_left hw) (b9 h z m))
     · let U:=S.erase (a8 d a b);have n:=b8 h
       have hU:∀ v ∈ U,v ∈ w:=fun v hv=>(ma.mp (u v (mem_of_mem_erase hv))).resolve_right fun q=>n.not_mem_erase (ms.mp q▸hv)
       obtain ⟨p1,r1,r2,nr⟩:=a1 (n.erase _) e
       have rw':∀ v ∈ (U.erase a).erase b,v ∈ w:=fun v hv=>hU v (mem_of_mem_erase (mem_of_mem_erase hv))
       exact ⟨k+1,a::b::_,Nat.le_refl _,⟨a,b,_,d,_,_,hd,.refl _,pa,pb,e,fun q=>by rcases mc.mp q with j | q;exact hw (j.symm▸ha);rcases mc.mp q with j | q;exact hw (j.symm▸hb);exact hw (rw' _ q),r1,r2,nr,b7 ((perm_cons_erase m).trans (.cons _ p1.symm)) h⟩,fun v hv=>by rcases mc.mp hv with rfl | hv;exact ha;rcases mc.mp hv with rfl | hv;exact hb;exact rw' v hv⟩
 · exact ⟨k,S,by omega,h,fun a ha=>(ma.mp (u a ha)).resolve_right fun q=>m (ms.mp q▸ha)⟩
theorem f2 (i) (w:L a3) (j:Nat):(w.map (c1 i)).getD j false=c1 i (w.getD j a5):=by rw [gd,gd,getElem?_map];cases w[j]? with | none=>exact (c2 _).symm | some _=>rfl
theorem f4 (gs:L Gate) (i) (w:L a3) (hg:∀ g ∈ gs,G3 g):
  (d8 gs w).map (c1 i)=gs.foldl (fun (l:L B) g=>l++[g.op.eval (g.inputs.map (l.getD · false))]) (w.map (c1 i)):=by
 induction gs generalizing w with
 | nil=>rfl
 | cons g gs ih=>
  have rb:c1 i (d7 w g)=g.op.eval (g.inputs.map ((w.map (c1 i)).getD · false)):=by
   obtain ⟨o,l⟩:=g;have h:=hg ⟨o,l⟩ (.head _);simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at h;simp only [d7,f2]
   rcases h with rfl | rfl | rfl
   · clear ih hg;induction l with | nil=>exact c3 _ | cons a l h=>change c1 i (d4 false _ _)=_;rw [d5];exact congrArg (c1 i (w.getD a a5)&&·) h
   · clear ih hg;induction l with | nil=>exact c2 _ | cons a l h=>change c1 i (d4 true _ _)=_;rw [d5];exact congrArg (c1 i (w.getD a a5)||·) h
   · cases l with | nil=>change c1 i (a7 a5)= !false;rw [c4,c2] | cons=>exact c4 _ _
  change (d8 gs (w++[d7 w g])).map _ =_;rw [ih _ fun a ha=>hg a (.tail _ ha)];simp only [foldl_cons,map_append,map_singleton,rb]
abbrev f5 (R:Type):=R->B
def f6 {R} (a:f5 R):f5 R:=(!a ·)
def f7 {R} (o:B) (a b:f5 R):f5 R:=if o then fun r=>a r||b r else fun r=>a r&&b r
def f8 {R} (d:Nat) (a b:f5 R):f5 R:=if d=0 then f7 false a b else if d=1 then f7 true a b else if d=2 then f7 false a (f6 b) else f7 false (f6 a) b
def f9 {R} (a:f5 R):Prop:=∃ b:B,a=fun _=>b
noncomputable def g0 {R} (a:f5 R):Nat:=@ite _ (f9 a) (Classical.propDecidable _) 1 0
noncomputable def g1 {R} (xs:L (f5 R)):Nat:=(xs.map g0).sum
def g2 {R} (p:L (f5 R)) (v:f5 R):Prop:=v ∈ p\/f9 v\/f6 v ∈ p
def g4 {R} (r:L (f5 R)):Nat->L (f5 R)->Prop
 | 0,b=>b=r
 | p+1,c=>∃ (o:B) (bk:L (f5 R)) (a b:f5 R),g4 r p bk/\g2 bk a/\g2 bk b/\c=f7 o a b::bk
def g5 {R} (g:f5 R):Nat->L (f5 R)->Prop
 | 0,z=>Perm [g] z
 | s+1,z=>∃ (o:Nat) (u v:B) (a b:f5 R) (r:L (f5 R)),o<4/\(a::b::r).Perm z/\g5 g s (f8 o a b::b2 u a (b2 v b r))
theorem g9 {R} (a:f5 R):f6 (f6 a)=a:=funext fun r=>Bool.not_not (a r)
theorem h1 {R} {bk:L (f5 R)} {a} (h:g2 bk a):g2 bk (f6 a):=by rcases h with h | ⟨v,rfl⟩ | h;exact .inr (.inr ((g9 a).symm▸h));exact .inr (.inl ⟨!v,rfl⟩);exact .inl h
theorem h3 {R} {bk v} (w:f5 R) (h:g2 bk v):g2 (w::bk) v:=h.imp (.tail _) (Or.imp id (.tail _))
theorem h5 {R} {bk:L (f5 R)} {d a b} (hd:d<4) (ha:g2 bk a) (hb:g2 bk b):∃ o x y,f8 d a b=f7 o x y/\g2 bk x/\g2 bk y/\g0 x=g0 a/\g0 y=g0 b:=by
 have ci:∀ z:f5 R,g0 (f6 z)=g0 z:=fun z=>by
  have e:f9 (f6 z)↔f9 z:=⟨fun ⟨v,hv⟩=>⟨!v,g9 z▸congrArg f6 hv⟩,fun ⟨v,hv⟩=>⟨!v,hv▸rfl⟩⟩
  unfold g0;by_cases h:f9 z;simp only [h,e.mpr h,it_];simp only [h,show ¬f9 (f6 z) from (h <| e.mp ·),if_]
 rcases b4 hd with rfl | rfl | rfl | rfl
 · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
 · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
 · exact ⟨false,a,f6 b,rfl,ha,h1 hb,rfl,ci b⟩
 · exact ⟨false,f6 a,b,rfl,h1 ha,hb,ci a,rfl⟩
theorem h7 {R} {g:f5 R} (c:¬f9 g) {s ws} (h:g5 g s ws) (rt:L (f5 R)) {p bk} (hp:g4 rt p bk) (hs:∀ a ∈ ws,g2 bk a):
  ∃ q n,g4 rt q n/\g2 n g/\q+g1 ws<=p+s:=by
 induction s generalizing ws p bk with
 | zero=>refine ⟨p,bk,hp,hs g (h.mem_iff.mp (.head _)),?_⟩;unfold g1;rw [a0s (h.symm.map g0)];simp only [mp,map_nil,sum_cons,sum_nil,g0,c,if_];omega
 | succ s ih=>
  obtain ⟨op,u,v,a,b,r,hd,pm,tl⟩:=h
  have s':∀ w ∈ a::b::r,g2 bk w:=fun w hw=>hs w (pm.mem_iff.mp hw)
  obtain ⟨o,x,y,eq,hx,hy,cx,cy⟩:=h5 hd (s' a (.head _)) (s' b (.tail _ (.head _)))
  have ext:∃ q0 b0,g4 rt q0 b0/\g2 b0 (f7 o x y)/\(∀ w,g2 bk w->g2 b0 w)/\q0+g0 x+g0 y<=p+1+g0 (f7 o x y):=by
   by_cases cc:f9 x\/f9 y
   · refine ⟨p,bk,hp,?_,fun _ h=>h,?_⟩
     · have fc:∀ (o w:B) (z:f5 R),g2 bk z->g2 bk (f7 o (fun _=>w) z):=fun o w z hz=>by cases o<;>cases w;exact .inr (.inl ⟨false,rfl⟩);exact (show f7 false (fun _=>true) z=z from funext fun _=>bta _).symm▸hz;exact (show f7 true (fun _=>false) z=z from funext fun _=>bfo _).symm▸hz;exact .inr (.inl ⟨true,rfl⟩)
       rcases cc with ⟨w,rfl⟩ | ⟨w,rfl⟩;exact fc o w y hy;rw [show f7 o x _ =f7 o (fun _=>w) x from funext fun t=>by cases o;exact Bool.and_comm ..;exact Bool.or_comm ..];exact fc o w x hx
     · have bc:f9 x->f9 y->f9 (f7 o x y):=fun ⟨_,e1⟩ ⟨_,e2⟩=>by subst e1 e2;cases o<;>exact ⟨_,rfl⟩
       by_cases ca:f9 x<;>by_cases cb:f9 y<;>simp only [g0,ca,cb,it_,if_]<;>first | (simp only [bc ca cb,it_];omega) | omega | exact False.elim (cc.elim ca cb)
   · exact ⟨p+1,_,⟨o,bk,x,y,hp,hx,hy,rfl⟩,.inl (.head _),fun _=>h3 _,by simp only [g0,show ¬f9 x from (cc <| .inl ·),show ¬f9 y from (cc <| .inr ·),if_];omega⟩
  obtain ⟨q0,b0,hq0,hz,inc,le0⟩:=ext;rw [<-eq] at hz le0;rw [cx,cy] at le0
  obtain ⟨q,W,hW,hv,hl⟩:=ih tl hq0 fun w hw=>by rcases mc.mp hw with rfl | hh;exact hz;apply inc;apply s';rcases h6 hh with rfl | hh;exact .head _;exact .tail _ (mc.mpr (h6 hh))
  have he:g1 ws=g0 a+(g0 b+g1 r):=a0s (pm.symm.map g0)
  have mk:∀ (z:f5 R) xs k,g1 xs<=g1 (b2 k z xs):=fun _ _ k=>by cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
  have:=mk a (b2 v b r) u;have:=mk b r v
  change q+(g0 (f8 op a b)+g1 (b2 u a (b2 v b r)))<=q0+s at hl;exact ⟨q,W,hW,hv,by omega⟩
def h8 (a:a3):f5 a4:=(c1 · a)
def h9 (f:f5 a4):a3:=(BitVec.ofBoolListLE (ofFn f)).cast length_ofFn
theorem j0 (f:f5 a4) (r:a4):c1 r (h9 f)=f r:=by simp only [c1,h9,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,gd,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem j1 (v:a3):h9 (h8 v)=v:=c6 (j0 (h8 v))
theorem j4 (d:Nat) (a b:a3):h8 (a8 d a b)=f8 d (h8 a) (h8 b):=funext fun r=>by simp only [h8,c5,f8];split;rfl;split;rfl;split<;>rfl
theorem j5 {t u} (f:t->u) (d:B) (a:t) (l:L t):(b2 d a l).map f=b2 d (f a) (l.map f):=by cases d<;>rfl
theorem j6 {t} (k:B) (a:t) (l:L t) (n:l.Nodup) (h:a ∉ l):(b2 k a l).Nodup:=by cases k;exact n;exact nc.mpr ⟨h,n⟩
theorem j7 {T:a3} {k S} (h:b3 T k S):g5 (h8 T) k (S.map h8):=by
 induction k generalizing S with
 | zero=>exact h.1.symm.map h8
 | succ _ ih=>obtain ⟨a,b,r,d,u,v,hd,hp,_,_,_,_,_,_,_,tl⟩:=h;have h1:=ih tl;rw [mp,j5,j5,j4] at h1;exact ⟨d,u,v,h8 a,h8 b,r.map h8,hd,hp.map h8,h1⟩
theorem k0 {bk:L (f5 a4)} {a} (h:g2 bk a):e0 ((bk.map h9).map c7) (h9 a):=by
 rcases h with m | ⟨b,rfl⟩ | m
 · exact .inl (m3m (m3m m))
 · exact e6 (by cases b;exact .inl (c6 fun i=>(j0 _ i).trans (c2 i).symm);exact .inr (c6 fun i=>(j0 _ i).trans (c3 i).symm))
 · exact .inl (by rw [<-d1,<-show h9 (f6 a)=a7 (h9 a) from c6 fun r=>by rw [j0,c4,j0];rfl];exact m3m (m3m m))
def k2 (a:a3):B:= !(c1 0 a)
theorem k3 {w:L a3} (h:w.all k2=true):w.map c7=w:=
 (map_congr_left fun a ha=>by have hw:=ae.mp h a ha;simp only [k2,bn] at hw;simp only [c7,hw,bf,if_];rfl).trans (map_id w)
theorem k5 {T k S} (h:b3 T k S) {r s:a4} (df:c1 r T≠c1 s T):∃ a ∈ S,c1 r a≠c1 s a:=by
 induction k generalizing S with
 | zero=>exact ⟨T,h.1.mem_iff.mpr (.head _),df⟩
 | succ _ ih=>
  obtain ⟨a,b,_,_,_,_,_,hp,_,_,_,_,_,_,_,tl⟩:=h;obtain ⟨v,hv,hd⟩:=ih tl
  rcases mc.mp hv with rfl | hu
  · by_cases e:c1 r a=c1 s a;exact ⟨b,hp.mem_iff.mp (.tail _ (.head _)),fun q=>hd (by rw [c5,c5,e,q])⟩;exact ⟨a,hp.mem_iff.mp (.head _),e⟩
  · refine ⟨v,hp.mem_iff.mp ?_,hd⟩;rcases h6 hu with rfl | hu;exact .head _;rcases h6 hu with rfl | hu;exact .tail _ (.head _);exact .tail _ (.tail _ hu)
def k8 (rt:L a3) (T:a3) (L:Nat):Prop:=∀ p bk,g4 (rt.map h8) p bk->g2 bk (h8 T)->L<=p
def k9 (T:a3) (c:Nat) (S:L a3):Prop:=∀ k,k<=c->¬b3 T k S
theorem m0 {T c S S'} (p:S.Perm S') (h:k9 T c S):k9 T c S':=fun k hk r=>h k hk (b7 p.symm r)
def m1 (T:a3) (rt:L a3) (a:a3):Prop:=∃ r s:a4,c1 r T≠c1 s T/\∀ v ∈ rt,v≠a->c1 r v=c1 s v
theorem m2 {rt T L} (hp:a9 T) (nT:k2 T=true) (nd:rt.Nodup) (nR:rt.all k2=true) (es:∀ a ∈ rt,m1 T rt a) (no:k9 T L rt):k8 rt T (L+1):=by
 intro p bk h ha
 have k1:∀ {p bk},g4 (rt.map h8) p bk->∀ {k S},b3 T k S->(∀ a ∈ S,a ∈ (bk.map h9).map c7)->∃ l V,l<=p+k/\b3 T l V/\∀ a ∈ V,a ∈ rt:=by
  intro p bk hp';induction p generalizing bk with
  | zero=>subst hp';intro k S r u;simp only [map_map,Function.comp_def,j1,map_id',k3 nR] at u;exact ⟨k,S,by omega,r,u⟩
  | succ p ih=>
   obtain ⟨d,b0,a,b,h0,ha',hb',rfl⟩:=hp';intro k S r u
   rw [mp,mp,show h9 (f7 d a b)=d4 d (h9 a) (h9 b) from c6 fun q=>by rw [j0,d5,j0,j0];cases d<;>rfl] at u
   obtain ⟨k',S',hk,r',s'⟩:=f0 (c:=1) r ((e5 d (k0 ha') (k0 hb')).imp id (⟨rfl,·⟩)) fun x m=>(mc.mp (u x m)).elim (fun e=>ma.mpr (.inr (ms.mpr e))) (ma.mpr <| .inl ·)
   obtain ⟨l,V,hl,hr,hs⟩:=ih h0 r' s';exact ⟨l,V,by omega,hr,hs⟩
 have hm:=k0 ha;rw [j1] at hm;unfold e0 at hm;rw [show c7 T=T by simp only [k2,bn] at nT;simp only [c7,nT,bf,if_]] at hm
 obtain ⟨k,S,hk,r,hs⟩:=k1 h (k:=0) (S:=[T]) ⟨.refl _,hp⟩ fun a ha=>ms.mp ha▸hm.resolve_right (· hp)
 have sub:∀ a ∈ rt,a ∈ S:=fun a ha=>by obtain ⟨x,y,hd,iso⟩:=es a ha;obtain ⟨v,hv,hdv⟩:=k5 r hd;by_cases e:v=a;exact e▸hv;exact False.elim (hdv (iso v (hs v hv) e))
 exact Nat.le_of_not_lt fun sm=>no k (by omega) (b7 (a0 nd (Nat.le_antisymm (a0l nd sub) (a0l (b8 r) hs)) sub).symm r)
theorem m3 {v:a3} (hv:a9 v):¬f9 (h8 v):=fun ⟨b,h⟩=>by cases b;exact hv.1 (c6 fun i=>(congrFun h i).trans (c2 i).symm);exact hv.2 (c6 fun i=>(congrFun h i).trans (c3 i).symm)
def m4 (a:Nat):a3:=BitVec.ofNat 64 a
def m5:Nat:=18446744073709551615
def m6 (w p:Nat):B:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem m7 (w p:Nat):m6 w p=w.testBit p:=by
 unfold m6;rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
 show (w/2^p%2==1)=(w/2^p%2!=0);rcases m2o (w/2^p) with h | h<;>rw [h]<;>rfl
def m8 (w m:Nat):B:= !(Nat.beq (Nat.land w m) 0)
def m9:Nat->Nat | 0=>12297829382473034410 | 1=>14757395258967641292 | 2=>17361641481138401520 | 3=>18374966859414961920 | 4=>18446462603027742720 | _=>18446744069414584320
def n0 (o a b:Nat):Nat:=bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem n1 (r:a4) (a:Nat):c1 r (m4 a)=a.testBit r.val:=by simp only [c1,m4,BitVec.getLsbD_ofNat,r.isLt,dt,bta]
theorem n2 (a b i:Nat):(Nat.land a b).testBit i=(a.testBit i&&b.testBit i):=Nat.testBit_and ..
theorem n3 (a b i:Nat):(Nat.lor a b).testBit i=(a.testBit i||b.testBit i):=Nat.testBit_or ..
theorem n4 (a b i:Nat):(Nat.xor a b).testBit i=(a.testBit i^^b.testBit i):=Nat.testBit_xor ..
theorem n5 {a b:Nat} (h:a≠b):Nat.beq a b=false:=by cases e:Nat.beq a b;rfl;exact absurd (be e) h
theorem n6 (w p:Nat):m8 w (Nat.pow 2 p)=w.testBit p:=by
 unfold m8;cases hw:w.testBit p
 · rw [show Nat.land w (Nat.pow 2 p)=0 from eqb fun i=>by rw [n2,show Nat.pow 2 p=2^p from rfl,Nat.testBit_two_pow,bz];by_cases hi:p=i;subst hi;rw [hw];rfl;simp only [hi,df,baf]];rfl
 · rw [n5 fun hz=>by have h:=congrArg (·.testBit p) hz;rw [n2,show Nat.pow 2 p=2^p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,bat,hw,bz] at h;cases h];rfl
theorem n7 (o a b:Nat):m4 (n0 o a b)=a8 o (m4 a) (m4 b):=c6 fun r=>by
 rw [c5,n1,n1,n1]
 by_cases h0:o=0;subst h0;exact Nat.testBit_and ..
 by_cases h1:o=1;subst h1;exact Nat.testBit_or ..
 by_cases h2:o=2
 · subst h2;change (Nat.xor a (Nat.land a b)).testBit r.val=_;rw [n4,n2];cases a.testBit r.val<;>cases b.testBit r.val<;>rfl
 · unfold n0;rw [n5 h0,n5 h1,n5 h2];simp only [bcf,h0,h1,h2,if_,n4,n2];cases a.testBit r.val<;>cases b.testBit r.val<;>rfl
theorem o0 {a b:Nat} (ha:a<2^64) (hb:b<2^64) (h:m4 a=m4 b):a=b:=by have:=congrArg BitVec.toNat h;simpa only [m4,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def o1 (R:LN):L a3:=R.map (m4 <| m9 ·)
def LowN (u:B) (R:LN) (T L:Nat):Prop:=u=true->k8 (o1 R) (m4 T) L
def baseOK (T:Nat) (R:LN) (E:L N3):B:=decide (T<2^64)&& !(T.testBit 0)&&(E.map Prod.fst==R)&& !R.isEmpty&&decide (o1 R).Nodup&&R.all (fun i=> !((m9 i).testBit 0))&&E.all (fun e=>decide (e.2.1<64)&&decide (e.2.2<64)&&(T.testBit e.2.1!=T.testBit e.2.2)&&R.all (fun i=>i==e.1||(m9 i).testBit e.2.1==(m9 i).testBit e.2.2))
theorem o3 {T R E} (h:baseOK T R E=true):T<2^64/\k2 (m4 T)=true/\(o1 R).Nodup/\(o1 R).all k2=true/\(∀ a ∈ o1 R,m1 (m4 T) (o1 R) a)/\a9 (m4 T):=by
 simp only [baseOK,ba,decide_eq_true_eq,bq,bn,ae] at h
 obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,ne⟩,nd⟩,pr⟩,he⟩:=h
 have es:∀ a ∈ o1 R,m1 (m4 T) (o1 R) a:=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;rw [<-hE] at hi;obtain ⟨e,m,rfl⟩:=mm.mp hi;obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e m
  refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,fun eq=>by rw [n1,n1] at eq;simp only [eq,bne_self_eq_false,bf] at h3,fun v hv q=>?_⟩
  obtain ⟨j,hj,rfl⟩:=mm.mp hv;rw [n1,n1];have:=h4 j hj;simp only [bo,bq] at this;exact this.elim (fun h=>absurd (congrArg (m4 <| m9 ·) h) q) id
 refine ⟨hT,by have:c1 0 (m4 T)=false:=(n1 0 T).trans h0;simp only [k2,this,bnf],nd,ae.mpr fun a ha=>by obtain ⟨i,hi,rfl⟩:=mm.mp ha;have:c1 0 (m4 (m9 i))=false:=(n1 0 _).trans (pr i hi);simp only [k2,this,bnf],es,?_⟩
 cases R with | nil=>cases ne | cons i _=>obtain ⟨r,s,hd,_⟩:=es (m4 (m9 i)) (m3m (.head _));exact ⟨fun q=>hd (by rw [q,c2,c2]),fun q=>hd (by rw [q,c3,c3])⟩
theorem lowCount {u T R E K} (hB:baseOK T R E=true) (h:K+2<=R.length):LowN u R T (K+1):=fun _=>
 have b:=o3 hB;m2 b.2.2.2.2.2 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 fun k hk r=>by have:=c0 r;rw [o1,length_map] at this;omega
theorem o5:∀ (i:Fin 6) (q:a4),(m9 i.val).testBit q.val=q.val.testBit i.val:=by decide+kernel
def o8 (b:B):Nat:=bif b then 1 else 0
def o9 (r:LN) (a b z:Nat) (u v:B):L a3:=m4 z::b2 u (m4 a) (b2 v (m4 b) (r.map m4))
def p0 (z:Nat) (l:LN):B:=l.any (Nat.beq · z)
def p1 (r:LN) (a b z:Nat) (u v:B):LN:=z::(bif u then a::(bif v then b::r else r) else bif v then b::r else r)
theorem p2 (r:LN) (a b z:Nat) (u v:B):(p1 r a b z u v).map m4=o9 r a b z u v:=by cases u<;>cases v<;>rfl
def p5:L t->Nat->Option t | [],_=>none | x::_,0=>some x | _::xs,n+1=>p5 xs n
theorem p6:∀ {l:L t} {n:Nat} {x:t},p5 l n=some x->x ∈ l | [],_,_,h=>by cases h | _::_,0,_,h=>by cases h;exact .head _ | _::_,_+1,_,h=>.tail _ (p6 h)
def p7:LN->B | []=>true | [x]=>Nat.blt x (2^64) | x::y::l=>Nat.blt x y&&p7 (y::l)
theorem p8 {l:LN} (h:p7 l=true):l.Pairwise (·<·)/\∀ x ∈ l,x<2^64:=by
 induction l with
 | nil=>exact ⟨.nil,fun _ h=>by cases h⟩
 | cons x l ih=>cases l with
  | nil=>simp only [p7,bl] at h;exact ⟨pairwise_cons.mpr ⟨fun _ m=>(by cases m),.nil⟩,fun v hv=>ms.mp hv▸h⟩
  | cons y l=>
   simp only [p7,ba,bl] at h;obtain ⟨i1,i2⟩:=ih h.2;have hy:=pairwise_cons.mp i1
   exact ⟨pairwise_cons.mpr ⟨fun v hv=>(mc.mp hv).elim (·▸h.1) (Nat.lt_trans h.1 <| hy.1 v ·),i1⟩,fun v hv=>(mc.mp hv).elim (·▸Nat.lt_trans h.1 (i2 y (.head _))) (i2 v)⟩
def LevelN (u:B) (T k:Nat) (Ws:L LN):Prop:=u=true->∀ s ∈ Ws,k9 (m4 T) k (s.map m4)
theorem LevelN_nil (u T k):LevelN u T k []:=fun _ _ h=>by cases h
theorem LevelN_append {u T k D1 D2} (h1:LevelN u T k D1) (h2:LevelN u T k D2):LevelN u T k (D1++D2):=fun hu s hs=>(ma.mp hs).elim (h1 hu s) (h2 hu s)
theorem lowSearch {u R T E K W'} (hB:baseOK T R E=true) (hI:LevelN u T K W') (h:W'.contains (R.map m9)=true):LowN u R T (K+1):=fun hu=>by
 have b:=o3 hB;apply m2 b.2.2.2.2.2 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1
 simp only [cm,decide_eq_true_eq] at h;simpa only [o1,map_map,Function.comp_def] using hI hu (R.map m9) h
def q3 {R S:Type} (f:S->R) (a:f5 R):f5 S:=(a <| f ·)
theorem q5 {R S:Type} (f:S->R) {g s ws} (h:g5 g s ws) (nc:¬f9 (q3 f g)) {rt:L (f5 S)} {p bk L} (hp:g4 rt p bk) (hs:∀ a ∈ ws.map (q3 f),g2 bk a) (hl:∀ q bs,g4 rt q bs->g2 bs (q3 f g)->L<=q):
  L+g1 (ws.map (q3 f))<=p+s:=by
 have qr:∀ {s ws},g5 g s ws->g5 (q3 f g) s (ws.map (q3 f)):=by
  intro s;induction s with
  | zero=>intro _ h;exact h.map (q3 f)
  | succ _ ih=>
   intro _ ⟨o,u,v,a,b,r,hd,pm,tl⟩
   have h1:=ih tl;rw [mp,j5,j5,show q3 f (f8 o a b)=f8 o (q3 f a) (q3 f b) by unfold q3 f8;split;rfl;split;rfl;split<;>rfl] at h1
   exact ⟨o,u,v,q3 f a,q3 f b,r.map (q3 f),hd,pm.map (q3 f),h1⟩
 obtain ⟨q,bs,hq,ht,hle⟩:=h7 nc (qr h) rt hp hs;have:=hl q bs hq ht;omega
abbrev SliceD:=Nat×Nat×LN×B
def SliceProp (u:B) (R:LN) (T:Nat) (s:SliceD):Prop:=
 u=true->(∃ (f:a4->a4) (rt:L a3),(∀ r,c1 (f r) (m4 s.1)=true)/\(∀ a ∈ o1 R,g2 (rt.map h8) (q3 f (h8 a)))/\¬f9 (q3 f (h8 (m4 T)))/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->s.2.1<=p)/\∀ v ∈ s.2.2.1,v ∈ R
def q6:LN->B | []=>true | x::xs=> !(xs.contains x)&&q6 xs
def q8:LN->Nat->Nat->Nat | [],w,_=>w | v::vs,w,r=>q8 vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r/2)
theorem q9 (v i:Nat) (b:B):(if b=true then Nat.pow 2 v else 0:Nat).testBit i=(b&&decide (i=v)):=by
 cases b;exact bz _;simp only [↓reduceIte,bta,show Nat.pow 2 v=2^v from rfl,Nat.testBit_two_pow];by_cases h:i=v;subst h;simp only [dt];simp only [h,Ne.symm h,df]
theorem r1 (vs:LN) (w r i:Nat) (hi:i ∉ vs):(q8 vs w r).testBit i=w.testBit i:=by
 induction vs generalizing w r with | nil=>rfl | cons v vs ih=>rw [q8,ih _ _ (hi <| .tail _ ·),n3,q9,decide_eq_false (fun h:i=v=>hi (h▸.head _)),baf,bof]
def r3 (u:B) (R:LN) (T:Nat) (R':LN) (G d:Nat) (vs:LN) (w:Nat) (fl:B):B:=
 (!fl||u)&&Nat.blt w 64&&R.all (Nat.blt · 6)&&vs.all (fun v=>R.contains v&& !(m6 w v))&&q6 vs&&(range vs.length).all (fun j=>Nat.blt j 6&&R'.contains j)&&(range 64).all (fun r=>let q:=q8 vs w r;m6 d q&&((m6 T q^^fl)==m6 G r))
theorem mkSlice {u R T E R' E' G d L vs w fl} (_ :baseOK T R E=true) (hB':baseOK G R' E'=true) (hL:LowN u R' G L) (h:r3 u R T R' G d vs w fl=true):SliceProp u R T (d,L,vs,fl):=fun hu=>by
 have b':=o3 hB'
 simp only [r3,m7,ba,ae,mem_range,bo,bq,bn,bl,cm,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨⟨⟨_,w6⟩,R6⟩,hvs⟩,hnd⟩,hR'⟩,hr⟩:=h
 have ndv:vs.Nodup:=by clear hvs hR' hr;induction vs with | nil=>exact .nil | cons _ _ ih=>simp only [q6,ba,bn,cm,decide_eq_false_iff_not] at hnd;exact nc.mpr ⟨hnd.1,ih hnd.2⟩
 have r0:∀ (vs:LN) w r,w<64->(∀ v ∈ vs,v<6)->q8 vs w r<64:=fun vs=>by
  induction vs with | nil=>exact fun _ _ hw _=>hw | cons v vs ih=>intro w r hw hv;exact ih _ _ (by change Nat.lor w _<2^6;refine Nat.or_lt_two_pow hw ?_;split;exact Nat.pow_lt_pow_right (by decide) (hv v (.head _));decide) fun x hx=>hv x (.tail _ hx)
 have r2:∀ (vs:LN) w r j (_ :j<vs.length),vs.Nodup->(∀ v ∈ vs,w.testBit v=false)->(q8 vs w r).testBit vs[j]=r.testBit j:=fun vs=>by
  induction vs with
  | nil=>intro _ _ _ hj;cases hj
  | cons v vs ih=>
   intro w r j hj nd hw;obtain ⟨vn,nd'⟩:=nc.mp nd;cases j with
   | zero=>
    have hm:Nat.beq (Nat.mod r 2) 1=r.testBit 0:=by change (r%2==1)=r.testBit 0;rw [Nat.testBit_zero];rcases m2o r with h | h<;>rw [h]<;>rfl
    simp only [q8,getElem_cons_zero];rw [r1 vs _ _ v vn,n3,q9,hw v (.head _),hm,decide_eq_true rfl,bat,bfo]
   | succ j=>
    simp only [q8,getElem_cons_succ];rw [ih _ (r/2) j (Nat.lt_of_succ_lt_succ hj) nd' fun x hx=>by rw [n3,q9,hw x (.tail _ hx),decide_eq_false fun h:x=v=>vn (h▸hx),baf,bof]]
    rw [<-Nat.pow_one 2,<-Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,Nat.add_comm 1 j]
 let f:a4->a4:=fun r=>⟨q8 vs w r.val,r0 vs w r.val w6 fun v hv=>R6 v (hvs v hv).1⟩
 have hav:∀ a ∈ o1 R,g2 ((o1 R').map h8) (q3 f (h8 a)):=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;have i6:=R6 i hi
  by_cases iv:i ∈ vs
  · obtain ⟨j,hj,rfl⟩:=mem_iff_getElem.mp iv;obtain ⟨j6,jR⟩:=hR' j hj
    rw [show q3 f (h8 (m4 (m9 vs[j])))=h8 (m4 (m9 j)) from funext fun r=>by change c1 (f r) _ =c1 r _;rw [n1,n1,o5 ⟨vs[j],i6⟩ (f r),o5 ⟨j,j6⟩ r];exact r2 vs w r.val j hj ndv fun x hx=>(hvs x hx).2]
    exact .inl (m3m (m3m jR))
  · exact .inr (.inl ⟨w.testBit i,funext fun r=>by change c1 (f r) _ =_;rw [n1,o5 ⟨i,i6⟩ (f r)];exact r1 vs w r.val i iv⟩)
 have obs:q3 f (h8 (m4 T))=if fl then f6 (h8 (m4 G)) else h8 (m4 G):=funext fun r=>by
  have q:=(hr r.val r.isLt).2;change c1 (f r) (m4 T)=_;rw [n1];cases fl<;>simp only [Bool.xor_false,Bool.xor_true,bf,it_,if_] at q ⊢;exact q.trans (n1 r G).symm;change _ = !(c1 r (m4 G));rw [n1,<-q,Bool.not_not]
 refine ⟨⟨f,o1 R',fun r=>(n1 (f r) d).trans (hr r.val r.isLt).1,hav,?_,?_⟩,fun v hv=>(hvs v hv).1⟩
 · rw [obs];cases fl;exact m3 b'.2.2.2.2.2;exact fun ⟨v,hv⟩=>m3 b'.2.2.2.2.2 ⟨!v,g9 (h8 (m4 G))▸congrArg f6 hv⟩
 · rw [obs];cases fl;exact hL hu;exact fun p bk hrp ha=>hL hu p bk hrp (g9 (h8 (m4 G))▸h1 ha)
def u3 (d v:Nat):B:=let m:=Nat.land v d;Nat.beq m 0||Nat.beq m d
def r5 (d v:Nat):Nat:=bif u3 d v then 1 else 0
def r6 (d:Nat):LN->Nat | []=>0 | v::l=>Nat.add (r5 d v) (r6 d l)
def r7 (u:B) (P:LN):L N3->LN | []=>P | c::cs=>r7 u (bif (u||Nat.blt c.1 2) then P++[n0 c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def r8 (d:Nat) (vs:LN):LN:=vs.map fun v=>Nat.land (m9 v) d
abbrev r9 (f:a4->a4) (v:Nat):f5 a4:=q3 f (h8 (m4 v))
def t0 (f:a4->a4) (bk:L (f5 a4)) (P:LN):Prop:=∀ v ∈ P,g2 bk (r9 f v)
theorem t1 {f:a4->a4} {d:Nat} (dm:∀ r,c1 (f r) (m4 d)=true) (v:Nat):r9 f (Nat.land v d)=r9 f v:=funext fun r=>by have h:=dm r;rw [n1] at h;unfold r9 q3 h8;rw [n1,n1,n2,h,bat]
theorem t5 {f:a4->a4} {d:Nat} (dm:∀ r,c1 (f r) (m4 d)=true) (v:Nat):r5 d v<=g0 (r9 f v):=by
 unfold r5;cases h:u3 d v;exact Nat.zero_le _
 have c:f9 (r9 f v):=by rw [<-t1 dm v];unfold u3 at h;rw [bo] at h;rcases h with h | h;exact ⟨false,funext fun r=>by rw [be h];exact (n1 (f r) 0).trans (bz _)⟩;exact ⟨true,funext fun r=>by rw [be h];exact dm r⟩
 simp only [g0,c,↓reduceIte];exact Nat.le_refl 1
theorem t7 {f:a4->a4} {rt bk p P} (o a b:Nat) (hr:g4 rt p bk) (hP:t0 f bk P) (ha:g2 bk (r9 f a)) (hb:g2 bk (r9 f b)):
  ∃ nxt,g4 rt (p+1) nxt/\t0 f nxt P/\g2 nxt (r9 f (n0 o a b))/\∀ v,g2 bk v->g2 nxt v:=by
 obtain ⟨e,he,eq⟩:∃ e,e<4/\∀ x y,a8 o x y=a8 e x y:=if h:o<4 then ⟨o,h,fun _ _=>rfl⟩ else ⟨3,by decide,fun x y=>by simp only [a8,show o≠0 by omega,show o≠1 by omega,show o≠2 by omega,Nat.reduceEqDiff,if_]⟩
 have hn:r9 f (n0 o a b)=f8 e (r9 f a) (r9 f b):=by unfold r9;rw [n7,eq,j4];unfold q3 f8;split;rfl;split;rfl;split<;>rfl
 obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=h5 he ha hb
 exact ⟨_,⟨op,bk,x,y,hr,hx,hy,rfl⟩,fun v hv=>h3 _ (hP v hv),by rw [hn,e1];exact .inl (.head _),fun _=>h3 _⟩
abbrev u0:=Nat×Nat×Nat×LN
def u1 (d:Nat) (P:LN) (m:Nat):B:=let dm:=Nat.xor d m;P.any fun x=>Nat.beq x m||Nat.beq x dm
def u2 (d:Nat) (P:LN):LN->Nat->Option Nat | [],a=>some a | v::vs,a=>let m:=Nat.land v d;if Nat.beq m 0||Nat.beq m d then u2 d P vs (Nat.add a 1) else if u1 d P m then u2 d P vs a else none
def k7b_2 (k:Nat) (r:LN) (a b z:Nat) (u v:B) (c:u0):B:=
 match u2 c.1 c.2.2.2 r 0 with
 | none=>false
 | some s0=>
  let ma:=Nat.land a c.1;let ca:=Nat.beq ma 0||Nat.beq ma c.1
  if u&& !(ca||u1 c.1 c.2.2.2 ma) then false else
  let mb:=Nat.land b c.1;let cb:=Nat.beq mb 0||Nat.beq mb c.1
  if v&& !(cb||u1 c.1 c.2.2.2 mb) then false else
  let mz:=Nat.land z c.1;let cz:=Nat.beq mz 0||Nat.beq mz c.1
  let s:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif u&&ca then 1 else 0) (bif v&&cb then 1 else 0)))
  if cz||u1 c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s)
  else (ca||u1 c.1 c.2.2.2 ma)&&(cb||u1 c.1 c.2.2.2 mb)&&Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 s)
def u9 (_ :LN) (T:Nat) (c:u0):Prop:=
 ∃ (f:a4->a4) (rt:L a3) (bk:L (f5 a4)),(∀ r,c1 (f r) (m4 c.1)=true)/\¬f9 (q3 f (h8 (m4 T)))/\g4 (rt.map h8) c.2.2.1 bk/\t0 f bk c.2.2.2/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->c.2.1<=p
theorem v0 {R T c k r a b o u v} (hc:u9 R T c) (h:k7b_2 k r a b (n0 o a b) u v c=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 rcases c with ⟨d,cL,cp,P⟩;obtain ⟨f,rt,bk,dm,nc,hr,hP,lo⟩:=hc;unfold k7b_2 at h;dsimp only at*
 have av:∀ {b' w},t0 f b' P->(u3 d w||u1 d P (Nat.land w d))=true->g2 b' (r9 f w):=fun {b' w} hP' hv=>by
  simp only [u3,u1,bo,an] at hv;rw [<-t1 dm w]
  rcases hv with (h | h) | ⟨x,hx,h | h⟩
  · rw [be h];exact .inr (.inl ⟨false,funext fun q=>(n1 (f q) 0).trans (bz _)⟩)
  · rw [be h];exact .inr (.inl ⟨true,funext fun q=>dm q⟩)
  · exact be h▸hP' x hx
  · have e:=hP' x hx;rw [be h,show r9 f (Nat.xor d (Nat.land w d))=f6 (r9 f (Nat.land w d)) from funext fun q=>by have hd:=dm q;rw [n1] at hd;unfold r9 q3 h8 f6;dsimp only;rw [n1,n1,n4,hd,Bool.true_xor]] at e;have e':=h1 e;rwa [g9] at e'
 have u5:∀ (l:LN) acc s0,u2 d P l acc=some s0->(∀ w ∈ l,g2 bk (r9 f w))/\acc+r6 d l=s0:=fun l=>by
  induction l with
  | nil=>intro _ _ h;simp only [u2,Option.some.injEq] at h;exact ⟨fun _ hv=>(by cases hv),by dsimp only [r6];omega⟩
  | cons w ws ih=>
   intro acc s0 h;unfold u2 at h;dsimp only at h
   cases hc:u3 d w
   · have c':=hc;unfold u3 at c';simp only [c',bf,↓reduceIte] at h
     cases ha:u1 d P (Nat.land w d);simp only [ha,bf,↓reduceIte] at h;cases h
     simp only [ha,↓reduceIte] at h;obtain ⟨i1,i2⟩:=ih acc s0 h
     exact ⟨fun x hx=>(mc.mp hx).elim (·▸av hP (by rw [ha,Bool.or_true])) (i1 x),by change acc+Nat.add (bif u3 d w then 1 else 0) (r6 d ws)=s0;rw [hc];simpa only [bcf,Nat.add_eq,Nat.zero_add] using i2⟩
   · have c':=hc;unfold u3 at c';simp only [c',↓reduceIte] at h;obtain ⟨i1,i2⟩:=ih (Nat.add acc 1) s0 h
     exact ⟨fun x hx=>(mc.mp hx).elim (·▸av hP (by rw [hc,Bool.true_or])) (i1 x),by change acc+Nat.add (bif u3 d w then 1 else 0) (r6 d ws)=s0;rw [hc];simp only [bct,Nat.add_eq] at i2 ⊢;omega⟩
 have hk:∀ (p c' u':B) {m:B},(if p&& !(c'||u') then false else m)=true->(p=true->(c'||u')=true)/\m=true:=fun p c' u' {m} h=>by
  cases p;exact ⟨fun h=>(by cases h),h⟩;cases hu:c'||u';simp only [hu,bnf,bta,↓reduceIte] at h;cases h;simp only [hu,bnt,baf,bf,↓reduceIte] at h;exact ⟨fun _=>rfl,h⟩
 cases hr0:u2 d P r 0 with | none=>rw [hr0] at h;cases h | some s0=>
  rw [hr0] at h;dsimp only at h;obtain ⟨h1,hs0⟩:=u5 r 0 s0 hr0;simp only [Nat.zero_add] at hs0
  obtain ⟨hka,h⟩:=hk u _ _ h;obtain ⟨hkb,h⟩:=hk v _ _ h
  have hs:s0+((bif u3 d (n0 o a b) then 1 else 0)+((bif u&&u3 d a then 1 else 0)+(bif v&&u3 d b then 1 else 0)))=r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0)):=by
   rw [<-hs0];unfold r5;cases u<;>cases v<;>simp only [bfa,bta,bcf,bct]<;>omega
  have key:∃ q b',g4 (rt.map h8) q b'/\t0 f b' P/\g2 b' (r9 f (n0 o a b))/\(∀ w,g2 bk w->g2 b' w)/\k+q<cL+(r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0))):=by
   cases hz:u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d)
   · have z':=hz;unfold u3 at z';simp only [z',bf,↓reduceIte,ba,bl] at h
     obtain ⟨⟨a',b'⟩,lt⟩:=h;obtain ⟨n,n1,n2,n3,n4⟩:=t7 o a b hr hP (av hP a') (av hP b')
     exact ⟨_,n,n1,n2,n3,n4,by simp only [Nat.add_eq] at lt;unfold u3 at hs;rwa [hs] at lt⟩
   · have z':=hz;unfold u3 at z';simp only [z',↓reduceIte,bl] at h
     exact ⟨_,bk,hr,hP,av hP hz,fun _ h=>h,by simp only [Nat.add_eq] at h;unfold u3 at hs;rwa [hs] at h⟩
  obtain ⟨q,b',r1,r2,r3,adv,r4⟩:=key;intro k' hkl run
  have km:((o9 r a b (n0 o a b) u v).map h8).map (q3 f)=r9 f (n0 o a b)::b2 u (r9 f a) (b2 v (r9 f b) (r.map (r9 f))):=by simp only [o9,mp,j5,map_map,Function.comp_def,r9]
  have sp:∀ w ∈ ((o9 r a b (n0 o a b) u v).map h8).map (q3 f),g2 b' w:=by
   rw [km];intro w hw;rcases mc.mp hw with rfl | hw;exact r3
   have m2:∀ {c:B} {x:f5 a4} {l},w ∈ b2 c x l->(c=true/\w=x)\/w ∈ l:=fun {c}=>by cases c;exact .inr;exact fun h=>(mc.mp h).imp (⟨rfl,·⟩) id
   rcases m2 hw with ⟨hu,rfl⟩ | hw;exact av r2 (hka hu)
   rcases m2 hw with ⟨hv,rfl⟩ | hw;exact av r2 (hkb hv)
   obtain ⟨x,hx,rfl⟩:=mm.mp hw;exact adv _ (h1 x hx)
  have bd:=q5 f (j7 run) nc r1 sp lo;rw [km] at bd
  change cL+(g0 (r9 f (n0 o a b))+g1 (b2 u (r9 f a) (b2 v (r9 f b) (r.map (r9 f)))))<=q+k' at bd
  have mk:∀ kp a (l:L (f5 a4)),(bif kp then r5 d a else 0)+g1 l<=g1 (b2 kp (r9 f a) l):=fun kp a l=>by cases kp;simp only [b2,bcf,bf,if_,Nat.zero_add,Nat.le_refl];exact Nat.add_le_add_right (t5 dm a) _
  have m3:∀ l:LN,r6 d l<=g1 (l.map (r9 f)):=fun l=>by induction l with | nil=>exact Nat.le_refl 0 | cons w _ ih=>rw [mp];exact Nat.add_le_add (t5 dm w) ih
  have:=mk u a (b2 v (r9 f b) (r.map (r9 f)));have:=mk v b (r.map (r9 f));have:=m3 r;have:=t5 dm (n0 o a b);omega
def mkCut (u:B) (Z:L SliceD) (c:Nat×L N3):u0:=let s:=Z.getD c.1 (0,0,[],false);(s.1,s.2.1,c.2.length,r7 u (r8 s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z:L SliceD} {C:L (Nat×L N3)} (hZ:∀ s ∈ Z,SliceProp u R T s) (hC:C.all (Nat.blt ·.1 Z.length)=true):u=true->∀ c ∈ C.map (mkCut u Z),u9 R T c:=fun hu c hc=>by
 subst hu;obtain ⟨q,hq,rfl⟩:=mm.mp hc
 have hi:q.1<Z.length:=by simpa only [bl] using ae.mp hC q hq
 have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by rw [gd,getElem?_eq_getElem hi];exact getElem_mem hi
 obtain ⟨⟨f,rt,dm,bs,nc,lo⟩,hv⟩:=hZ _ hm rfl
 have t9:∀ (cs:L N3) {bk p P},g4 (rt.map h8) p bk->t0 f bk P->∃ n,g4 (rt.map h8) (p+cs.length) n/\t0 f n (r7 true P cs):=fun cs=>by
  induction cs with
  | nil=>exact fun hr hP=>⟨_,hr,hP⟩
  | cons c cs ih=>
   intro bk p P hr hP
   have gd0:∀ i,g2 bk (r9 f (P.getD i 0)):=fun i=>by rw [gd];cases h:P[i]? with | none=>exact .inr (.inl ⟨false,funext fun r=>(n1 (f r) 0).trans (bz _)⟩) | some a=>exact hP a (mem_of_getElem? h)
   obtain ⟨n,h1,h2,h3,_⟩:=t7 c.1 _ _ hr hP (gd0 c.2.1) (gd0 c.2.2)
   obtain ⟨o,o1,o2⟩:=ih h1 fun v hv=>(ma.mp hv).elim (h2 v) (ms.mp ·▸h3)
   exact ⟨o,by rw [lc,show p+(cs.length+1)=p+1+cs.length by omega];exact o1,o2⟩
 have g0':g4 (rt.map h8) 0 (rt.map h8):=rfl
 obtain ⟨bk,b1,b2⟩:=t9 q.2 g0' fun v hv'=>by obtain ⟨j,hj,rfl⟩:=mm.mp hv';rw [t1 dm];exact bs _ (m3m (hv j hj))
 exact ⟨f,rt,bk,dm,nc,by simpa only [mkCut,Nat.zero_add] using b1,b2,lo⟩
def v1 (f:a4->a4) (a:a3):=h9 fun r=>c1 (f r) a
theorem v3 (f:a4->a4) (o:∀ y,∃ x,f x=y) {a b:a3} (h:v1 f a=v1 f b):a=b:=c6 fun r=>by obtain ⟨x,hx⟩:=o r;have e:=congrArg (c1 x) h;simp only [v1,j0,hx] at e;exact e
theorem v4 {T k S} (h:b3 T k S) (f:a4->a4) (o:∀ y,∃ x,f x=y):b3 (v1 f T) k (S.map (v1 f)):=by
 have vb:∀ d a b,v1 f (a8 d a b)=a8 d (v1 f a) (v1 f b):=fun d a b=>c6 fun r=>by simp only [v1,j0,c5]
 have pp:∀ v,a9 v->a9 (v1 f v):=fun v p=>⟨fun e=>p.1 (v3 f o (e.trans (c6 fun r=>by simp only [v1,j0,c2]).symm)),fun e=>p.2 (v3 f o (e.trans (c6 fun r=>by simp only [v1,j0,c3]).symm))⟩
 induction k generalizing S with
 | zero=>exact ⟨h.1.map (v1 f),pp _ h.2⟩
 | succ _ ih=>
  obtain ⟨a,b,r,d,u,v,hd,hp,ha,hb,e,hf,r1,r2,nr,tl⟩:=h;have h1:=ih tl;rw [mp,j5,j5,vb] at h1
  have ni:∀ x (l:L a3),x ∉ l->v1 f x ∉ l.map (v1 f):=fun x l hx m=>by obtain ⟨y,hy,q⟩:=mm.mp m;exact hx (v3 f o q▸hy)
  exact ⟨v1 f a,v1 f b,r.map (v1 f),d,u,v,hd,hp.map (v1 f),pp _ ha,pp _ hb,fun q=>e (v3 f o q),vb d a b▸ni _ _ hf,ni _ _ r1,ni _ _ r2,a2 nr fun _ _ _ _=>v3 f o,h1⟩
def v5:Nat->Nat | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360 | 3=>280375465148160 | _=>4294901760
def v6:Nat->Nat | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760 | 3=>71776119077928960 | _=>281470681743360
def v7:Nat->Nat | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495 | 3=>18374687579166474495 | _=>18446462598732906495
def v8:Nat->Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def v9 (i v:Nat):Nat:=Nat.lor (Nat.lor (Nat.land v (v7 i)) (Nat.land v (v5 i)<<<v8 i)) (Nat.land v (v6 i)>>>v8 i)
def x0 (i:Nat) (r:a4):a4:=if (v5 i).testBit r.val then Fin.ofNat 64 (r.val+v8 i) else if (v6 i).testBit r.val then Fin.ofNat 64 (r.val - v8 i) else r
def x1 (i:Nat) (r:a4):Prop:=
 ((v7 i).testBit r.val=true/\(x0 i r).val=r.val/\(decide (v8 i<=r.val)&&(v5 i).testBit (r.val - v8 i))=false/\(v6 i).testBit (v8 i+r.val)=false)\/
 ((v7 i).testBit r.val=false/\v8 i<=r.val/\(x0 i r).val=r.val - v8 i/\(v5 i).testBit (r.val - v8 i)=true/\(v6 i).testBit (v8 i+r.val)=false)\/
 ((v7 i).testBit r.val=false/\(x0 i r).val=v8 i+r.val/\(decide (v8 i<=r.val)&&(v5 i).testBit (r.val - v8 i))=false/\(v6 i).testBit (v8 i+r.val)=true)
theorem x2:∀ (i:Fin 5) (r:a4),x1 i.val r/\x0 i.val (x0 i.val r)=r:=by unfold x1;decide+kernel
theorem x3 (i:Nat) (hi:i<5) (v:Nat):m4 (v9 i v)=v1 (x0 i) (m4 v):=c6 fun r=>by
 simp only [v1,j0,n1,v9,n3,Nat.testBit_shiftRight,n2,show (Nat.land v (v5 i)<<<v8 i).testBit r.val=(decide (v8 i<=r.val)&&(v.testBit (r.val - v8 i)&&(v5 i).testBit (r.val - v8 i))) by rw [<-n2];simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (v5 i))]
 rcases (x2 ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
 · change (x0 i r).val=r.val at h2;rw [h2,h1,h4];cases hd:decide (v8 i<=r.val)<;>simp only [hd,bfa,bta] at h3 ⊢;simp only [bat,baf,bof];rw [h3];simp only [baf,bof,bat]
 · change (x0 i r).val=r.val - v8 i at h3;rw [h3,h1,h4,h5,decide_eq_true h2];simp only [baf,bat,bta,bfo,bof]
 · change (x0 i r).val=v8 i+r.val at h2;rw [h2,h1,h4];cases hd:decide (v8 i<=r.val)<;>simp only [hd,bfa,bta] at h3 ⊢;simp only [baf,bfo,bat];rw [h3];simp only [baf,bfo,bat]
def x4 (l:LN) (v:Nat):Nat:=l.foldl (fun v i=>v9 i v) v
theorem x5:∀ (l:LN) (_ :∀ i ∈ l,i<5) {a b:Nat},m4 (x4 l a)=m4 (x4 l b)->m4 a=m4 b
 | [],_,_,_,h=>h
 | i::l,hl,a,b,h=>by have hi:=hl i (.head _);have e:=x5 l (fun j hj=>hl j (.tail _ hj)) h;rw [x3 i hi a,x3 i hi b] at e;exact v3 (x0 i) (fun r=>⟨x0 i r,(x2 ⟨i,hi⟩ r).2⟩) e
def x6 (T:Nat) (l:LN):B:=l.all (Nat.blt · 5)&&Nat.beq (x4 l T) T
theorem x7 {T k} (l:LN) (hT:x6 T l=true) (s:LN) (h:k9 (m4 T) k ((s.map (x4 l)).map m4)):k9 (m4 T) k (s.map m4):=by
 simp only [x6,ba,ae,bl] at hT
 have hp:∀ (l:LN),(∀ i ∈ l,i<5)->∀ T (s:LN),k9 (m4 (x4 l T)) k ((s.map (x4 l)).map m4)->k9 (m4 T) k (s.map m4):=fun l=>by
  induction l with
  | nil=>exact fun _ _ s hs=>by rwa [show s.map (x4 [])=s from map_id s] at hs
  | cons i l ih=>
   intro hl T s hs;have hi:=hl i (.head _)
   have s':=ih (fun j hj=>hl j (.tail _ hj)) (v9 i T) (s.map (v9 i)) (by rwa [show (s.map (v9 i)).map (x4 l)=s.map (x4 (i::l)) by rw [map_map];rfl])
   intro k' hk run;have r2:=v4 run (x0 i) fun r=>⟨x0 i r,(x2 ⟨i,hi⟩ r).2⟩
   rw [<-x3 i hi T,<-show (s.map (v9 i)).map m4=(s.map m4).map (v1 (x0 i)) by simp only [map_map,Function.comp_def,x3 i hi]] at r2;exact s' k' hk r2
 exact hp l hT.1 T s (by rw [be hT.2];exact h)
abbrev y3:=Nat×Nat×Nat×Nat×Nat×Nat
abbrev y4:=Nat×Nat×Nat×Nat×Nat×Nat×Nat×Nat×B
def mkKwM (_ :y3):y4:=(0,0,0,0,0,0,0,0,false)
def ofL:LN->Nat | []=>0 | x::xs=>Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem z1 {v i:Nat} (h:v<2^i):v.testBit i=false:=by rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt h];rfl
theorem z3:∀ i a b,(Nat.sub a (Nat.land a b)).testBit i=(a.testBit i&& !(b.testBit i)):=fun i=>by
 have hm:∀ a b,(a&&&b)%2=a%2*(b%2):=fun a b=>by have t:=Nat.testBit_and a b 0;simp only [Nat.testBit_zero] at t;rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rcases m2o (a&&&b) with h3 | h3<;>rw [h1,h2,h3] at t ⊢<;>first | rfl | cases t
 induction i with
 | zero=>intro a b;have hl:a&&&b<=a:=Nat.and_le_left;have m:=hm a b;change (a - (a&&&b)).testBit 0=_;simp only [Nat.testBit_zero];rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rw [h1,h2] at m ⊢<;>have:(a - (a&&&b))%2=a%2 - (a&&&b)%2:=(by omega)<;>rw [this,h1,m]<;>decide
 | succ i ih=>
  intro a b;have hl:a&&&b<=a:=Nat.and_le_left;have m:=hm a b
  have hd:(a&&&b)/2=a/2&&&b/2:=by simpa only [Nat.pow_one] using @Nat.and_div_two_pow a b 1
  have hs:(a - (a&&&b))/2=a/2 - (a/2&&&b/2):=by rw [<-hd];rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rw [h1,h2] at m<;>omega
  change (a - (a&&&b)).testBit (i+1)=_;rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,hs];exact ih (a/2) (b/2)
def z7 (N:Nat):Nat->Nat | 0=>0 | m+1=>Nat.add 1 (Nat.mul (z7 N m) (Nat.pow 2 N))
theorem z8 (N:Nat):∀ m x,x<2^N->Nat.mul x (z7 N m)<2^(m*N)
 | 0,_,_=>by simp only [z7,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
 | m+1,x,hx=>by
  have ih:=z8 N m x hx;change x*z7 N m<_ at ih;change x*(1+z7 N m*2^N)<2^((m+1)*N)
  rw [Nat.mul_add,Nat.mul_one,<-Nat.mul_assoc,Nat.succ_mul,Nat.pow_add]
  exact Nat.lt_of_lt_of_le (by rw [Nat.succ_mul,Nat.add_comm];exact Nat.add_lt_add_left hx _) (Nat.mul_le_mul_right _ ih)
theorem z9 (N:Nat):∀ m x,x<2^N->∀ i j,i<m->j<N->(Nat.mul x (z7 N m)).testBit (i*N+j)=x.testBit j
 | 0,_,_,_,_,hi,_=>by omega
 | m+1,x,hx,i,j,hi,hj=>by
  rw [show Nat.mul x (z7 N (m+1))=2^N*Nat.mul x (z7 N m)+x by change x*(1+z7 N m*2^N)=_;rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,<-Nat.mul_assoc,Nat.mul_comm _ (2^N)];rfl,Nat.testBit_two_pow_mul_add _ hx]
  cases i with
  | zero=>simp only [Nat.zero_mul,Nat.zero_add,hj,it_]
  | succ i'=>have h0:¬(Nat.succ i'*N+j<N):=(by have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega);simp only [h0,↓reduceIte];rw [Nat.succ_mul,show i'*N+N+j - N=i'*N+j by omega];exact z9 N m x hx i' j (by omega) hj
def aa0 (bm pn w:Nat):LN->Nat | []=>0 | m::ms=>Nat.lor (bif m8 w m then bm else 0) (Nat.mul (aa0 bm pn w ms) pn)
theorem aa1 (N w:Nat):∀ P:LN,aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))<2^(P.length*N)
 | []=>by simp only [map_nil,aa0,length_nil,Nat.zero_mul,Nat.pow_zero];decide
 | p::ps=>by
  simp only [mp,aa0,lc,Nat.succ_mul,n6]
  refine Nat.or_lt_two_pow (Nat.lt_of_lt_of_le (by cases w.testBit p;exact Nat.two_pow_pos N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos) (pl (Nat.le_add_left N _))) ?_
  change aa0 _ _ _ _*2^N<2^(ps.length*N+N);rw [Nat.pow_add];exact Nat.mul_lt_mul_of_pos_right (aa1 N w ps) (Nat.two_pow_pos N)
theorem aa2 (N w:Nat):∀ (P:LN) i j (_ :i<P.length) (_ :j<N),(aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i*N+j)=w.testBit P[i]
 | [],_,_,hi,_=>by cases hi
 | p::ps,i,j,hi,hj=>by
  simp only [mp,aa0,n3,n6];let A:=aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))
  have hb:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0)<2^N:=by cases w.testBit p;exact Nat.two_pow_pos N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
  have hs:∀ k,(Nat.mul A (Nat.pow 2 N)).testBit k=(decide (k>=N)&&A.testBit (k - N)):=fun k=>by change (A*2^N).testBit k=_;rw [<-Nat.shiftLeft_eq,Nat.testBit_shiftLeft]
  cases i with
  | zero=>simp only [Nat.zero_mul,Nat.zero_add,getElem_cons_zero];rw [hs,decide_eq_false (by omega),bfa,bof];cases w.testBit p;exact bz _;change (2^N - 1).testBit j=true;rw [Nat.testBit_two_pow_sub_one,decide_eq_true hj]
  | succ i'=>
   have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i'*N+j)=false:=z1 (Nat.lt_of_lt_of_le hb (pl (by have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega)))
   simp only [getElem_cons_succ];rw [h1,bfo,hs,Nat.succ_mul,decide_eq_true (by omega),bta,show i'*N+N+j - N=i'*N+j by omega]
   exact aa2 N w ps i' j (Nat.lt_of_succ_lt_succ hi) hj
theorem aa6 {T k:Nat} {P Q l:LN} {m:Nat} (hP:P.all (fun p=>Nat.blt p 64&&T.testBit p)=true) (hQ:Q.all (fun q=>Nat.blt q 64&& !(T.testBit q))=true) (hlt:m<2^(P.length*Q.length)) (hne:Nat.beq m (2^(P.length*Q.length) - 1)=false) (hcov:∀ i j (_ :i<P.length) (_ :j<Q.length),∀ w ∈ l,m.testBit (i*Q.length+j)=false->w.testBit P[i]=w.testBit Q[j]):k9 (m4 T) k (l.map m4):=by
 have hex:∃ idx<P.length*Q.length,m.testBit idx=false:=Classical.byContradiction fun h=>by
  have heq:m=2^(P.length*Q.length) - 1:=eqb fun idx=>by
   rw [Nat.testBit_two_pow_sub_one];by_cases hi:idx<P.length*Q.length
   · simp only [hi,dt];cases hb:m.testBit idx;exact False.elim (h ⟨idx,hi,hb⟩);rfl
   · simp only [hi,df];exact z1 (Nat.lt_of_lt_of_le hlt (pl (by omega)))
  rw [heq,Nat.beq_refl] at hne;cases hne
 obtain ⟨d,hd,tb⟩:=hex
 have qp:0<Q.length:=Classical.byContradiction fun h=>by have:Q.length=0:=(by omega);rw [this,Nat.mul_zero] at hd;omega
 have hi:d/Q.length<P.length:=Nat.div_lt_of_lt_mul (Nat.mul_comm P.length Q.length▸hd)
 have hj:d%Q.length<Q.length:=Nat.mod_lt d qp
 have pi:=ae.mp hP P[d/Q.length] (getElem_mem hi);have qj:=ae.mp hQ Q[d%Q.length] (getElem_mem hj);simp only [ba,bl,bn] at pi qj
 intro _ _ run;obtain ⟨v,hv,ne⟩:=k5 run (r:=⟨P[d/Q.length],pi.1⟩) (s:=⟨Q[d%Q.length],qj.1⟩) (by rw [n1,n1,pi.2,qj.2];decide)
 obtain ⟨x,hx,rfl⟩:=mm.mp hv;apply ne;rw [n1,n1];exact hcov _ _ hi hj x hx ((Nat.mul_comm _ _▸Nat.div_add_mod d Q.length).symm▸tb)
def aa7:Nat->L t->L t->L (L t) | _,a,[]=>bif a.isEmpty then [] else [a.reverse] | 0,a,x::xs=>a.reverse::aa7 15 [x] xs | n+1,a,x::xs=>aa7 n (x::a) xs
def toC16 (l:L t):L (L t):=aa7 16 [] l
def aa8 (cs:L (L t)) (i:Nat):Option t:=match p5 cs (Nat.div i 16) with | some b=>p5 b (Nat.mod i 16) | none=>none
theorem aa9 {l:L t} {i:Nat} {x:t} (h:aa8 (toC16 l) i=some x):x ∈ l:=by
 have gm:∀ {l:L t} {k a b x},b ∈ aa7 k a l->x ∈ b->x ∈ a\/x ∈ l:=fun {l}=>by
  induction l with
  | nil=>intro _ a _ _ hb hx;unfold aa7 at hb;cases he:a.isEmpty<;>rw [he] at hb;rw [bcf,ms] at hb;exact .inl (mem_reverse.mp (hb▸hx));cases hb
  | cons _ _ ih=>
   intro k _ _ _ hb hx;cases k with
   | zero=>rcases mc.mp hb with rfl | hb;exact .inl (mem_reverse.mp hx);exact (ih hb hx).elim (fun h=>.inr (ms.mp h▸.head _)) (fun h=>.inr (.tail _ h))
   | succ=>exact (ih hb hx).elim (fun h=>(mc.mp h).elim (fun e=>.inr (e▸.head _)) .inl) (fun h=>.inr (.tail _ h))
 unfold aa8 at h;cases hb:p5 (toC16 l) (Nat.div i 16) with | none=>rw [hb] at h;cases h | some b=>rw [hb] at h;rcases gm (p6 hb) (p6 h) with hm | hm;cases hm;exact hm
abbrev Tabs:=L u0×L y3×L LN×LN×LN
def Tabs.cuts (t:Tabs):L u0:=t.1
def Tabs.kws (t:Tabs):L y3:=t.2.1
def Tabs.perms (t:Tabs):L LN:=t.2.2.1
def Tabs.mts (t:Tabs):LN:=t.2.2.2.1
def Tabs.xts (t:Tabs):LN:=t.2.2.2.2
abbrev q0:=Nat×Nat×Nat×Nat×Nat×L (L u0)×L LN×L (L LN)
def ab0 (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,k,n0,n1,nl,cs,ps,nx):=c
 bif Nat.blt i n0 then (match aa8 cs i with | some ct=>k7b_2 k r a b z u v ct | none=>false)
 else bif Nat.blt i n1 then false
 else let d:=Nat.sub i n1;match p5 ps (Nat.div d nl),aa8 nx (Nat.mod d nl) with | some l,some s=>let kd:=p1 r a b z u v;Nat.beq kd.length s.length&&(bif l.isEmpty then kd.all (p0 · s) else kd.all (fun w=>p0 (x4 l w) s)) | _,_=>false
def ab1:L N4->LN | []=>[0] | (_,_,_,kw)::ws=>match ab1 ws with | []=>[kw] | sf::sfs=>Nat.lor kw sf::sf::sfs
def ab2s (c:q0) (pq:LN) (a b z:Nat) (u v:B):LN->Option LN
 | c0::c1::c2::c3::rest=>
  if Nat.blt c0 c.2.2.1&&ab0 c pq a b z u v c0 then some (c0::c1::c2::c3::rest)
  else if Nat.blt c1 c.2.2.1&&ab0 c pq a b z u v c1 then some (c1::c0::c2::c3::rest)
  else if Nat.blt c2 c.2.2.1&&ab0 c pq a b z u v c2 then some (c2::c0::c1::c3::rest)
  else if Nat.blt c3 c.2.2.1&&ab0 c pq a b z u v c3 then some (c3::c0::c1::c2::rest)
  else match rest with | h::tl=>if ab0 c pq a b z u v h then some (if Nat.blt h c.2.2.1 then h::c0::c1::c2::tl else c0::c1::c2::c3::tl) else none | []=>none
 | _=>none
def ab2 (c:q0) (rl:Nat) (p q:LN) (a b z:Nat) (u v:B) (m:Nat):Option LN->Option LN
 | none=>none
 | some hs=>if Nat.blt c.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m c.1) then some hs
  else ab2s c (p++q) a b z u v hs
def ab3 (c:q0) (rl a b z ka kb kR kz:Nat) (p q hs:LN):Option LN:=
 let m:=Nat.lor kR kz
 ab2 c rl p q a b z false false m (ab2 c rl p q a b z false true (Nat.lor m kb) (ab2 c rl p q a b z true false (Nat.lor m ka) (ab2 c rl p q a b z true true (Nat.lor m (Nat.lor ka kb)) (some hs))))
def k7b_1 (c:q0) (rl:Nat) (s:LN) (a b z ka kb kR kz:Nat) (p q:LN):Option LN->Option LN
 | none=>none
 | some hs=>if Nat.beq z 0||Nat.beq z m5||p0 z s then some hs else ab3 c rl a b z ka kb kR kz p q hs
def ab4 (c:q0) (rl:Nat) (s:LN) (x y:N4) (kR:Nat) (p q hs:LN):Option LN:=
 let (a,ua,va,ka):=x;let (b,ub,vb,kb):=y
 let h:=k7b_1 c rl s a b (Nat.land a b) ka kb kR (Nat.xor (Nat.land ua ub) (Nat.land va vb)) p q (some hs)
 let h:=k7b_1 c rl s a b (Nat.lor a b) ka kb kR (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) p q h
 let h:=k7b_1 c rl s a b (Nat.xor a (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) p q h
 k7b_1 c rl s a b (Nat.xor b (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) p q h
def ab5 (c:q0) (rl:Nat) (s:LN) (x:N4) (p:LN):L N4->LN->LN->Nat->LN->Option LN
 | [],_,_,_,hs=>some hs
 | y::bs,_::q,_::sfs,pk,hs=>
  let sf:=match sfs with | z::_=>z | []=>0
  match ab4 c rl s x y (Nat.lor pk sf) p q hs with | none=>none | some hs'=>ab5 c rl s x (y.1::p) bs q sfs (Nat.lor pk y.2.2.2) hs'
 | _,_,_,_,hs=>some hs
def ab6 (c:q0) (rl:Nat) (s p:LN):L N4->LN->LN->Nat->LN->Option LN
 | [],_,_,_,hs=>some hs
 | x::as,_::q,_::sfs,pk,hs=>
  match ab5 c rl s x p as q sfs pk hs with | none=>none | some hs'=>ab6 c rl s (x.1::p) as q sfs (Nat.lor pk x.2.2.2) hs'
 | _,_,_,_,hs=>some hs
def ab7 (bm pn rm:Nat) (P Q:LN) (w:Nat):N4:=let u:=aa0 bm pn w P;let v:=Nat.mul (aa0 1 2 w Q) rm;(w,u,v,Nat.xor u v)
def ab8 (c:q0) (T bm pn rm:Nat) (P Q s hs:LN):Option LN:=if !(p7 s&& !(p0 T s)) then none else let wi:=s.map (ab7 bm pn rm P Q);match ab6 c (s.length - 2) s [] wi s (ab1 wi) 0 (0::1::2::3::hs) with | some (_::_::_::_::hs')=>some hs' | _=>none
def k7b_0 (c:q0) (T bm pn rm:Nat) (P Q:LN):L LN->LN->B | [],_=>true | s::ss,hs=>match ab8 c T bm pn rm P Q s hs with | none=>false | some hs'=>k7b_0 c T bm pn rm P Q ss hs'
def ab9 (u:B) (T k n0 n1 nl bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (_ :L (L y4)) (ps:L LN) (nx:L (L LN)) (Ws:L LN) (hs:LN):B:=
 u&&k7b_0 (am,k,n0,n1,nl,cs,ps,nx) T bm pn rm P Q Ws hs
abbrev TabsP (u:B) (R:LN) (T:Nat) (t:Tabs):Prop:=
 u=true->(∀ c ∈ t.cuts,u9 R T c)/\t.perms.all (x6 T)=true/\t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true/\t.xts.all (fun n=>Nat.blt n 64&& !(T.testBit n))=true
def ac0 (T:Nat) (t:Tabs):B:=t.perms.all (x6 T)&&t.mts.all (fun p=>Nat.blt p 64&&m6 T p)&&t.xts.all (fun n=>Nat.blt n 64&& !(m6 T n))
theorem mkTabsP {u R T t} (hc:u=true->∀ c ∈ t.cuts,u9 R T c) (h:ac0 T t=true):TabsP u R T t:=fun hu=>by simp only [ac0,m7,ba] at h;exact ⟨hc hu,h.1.1,h.1.2,h.2⟩
abbrev q1 (t:Tabs) (k:Nat) (nx:L LN):q0:=(2^(t.mts.length*t.xts.length) - 1,k,t.cuts.length,t.cuts.length+t.kws.length,nx.length,toC16 t.cuts,t.perms,toC16 nx)
def ac2 (P Q:LN) (x:N4):Prop:=x.2.1<2^(P.length*Q.length)/\x.2.2.1<2^(P.length*Q.length)/\x.2.2.2<2^(P.length*Q.length)/\x.1<2^64/\∀ i j (_ :i<P.length) (_ :j<Q.length),x.2.1.testBit (i*Q.length+j)=x.1.testBit P[i]/\x.2.2.1.testBit (i*Q.length+j)=x.1.testBit Q[j]/\x.2.2.2.testBit (i*Q.length+j)=(x.1.testBit P[i]!=x.1.testBit Q[j])
def ac3 (P Q:LN) (m:Nat) (l:LN):Prop:=m<2^(P.length*Q.length)/\∀ i j (_ :i<P.length) (_ :j<Q.length),∀ w ∈ l,m.testBit (i*Q.length+j)=false->w.testBit P[i]=w.testBit Q[j]
theorem ac4 {P Q m1 m2 l1 l2} (h1:ac3 P Q m1 l1) (h2:ac3 P Q m2 l2):ac3 P Q (Nat.lor m1 m2) (l1++l2):=
 ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm=>by rw [n3,Bool.or_eq_false_iff] at hm;exact (ma.mp hw).elim (h1.2 i j hi hj w · hm.1) (h2.2 i j hi hj w · hm.2)⟩
theorem ac5 {P Q x} (hx:ac2 P Q x):ac3 P Q x.2.2.2 [x.1]:=
 ⟨hx.2.2.1,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;have hb:=(hx.2.2.2.2 i j hi hj).2.2;rw [hm] at hb;revert hb;cases x.1.testBit P[i]<;>cases x.1.testBit Q[j]<;>decide⟩
theorem ac6 {P Q pk p} {x:N4} (hx:ac2 P Q x) (hk:ac3 P Q pk p):ac3 P Q (Nat.lor pk x.2.2.2) (x.1::p):=by
 have c:=ac4 (ac5 hx) hk;rwa [show Nat.lor x.2.2.2 pk=Nat.lor pk x.2.2.2 from Nat.or_comm ..] at c
theorem ac7 (P Q:LN):∀ (ws:L N4),(∀ x ∈ ws,ac2 P Q x)->ac3 P Q ((ab1 ws).headD 0) (ws.map Prod.fst)
 | [],_=>⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
 | x::xs,hxs=>by
  have ih:=ac7 P Q xs fun y hy=>hxs y (.tail _ hy);have hx:=ac5 (hxs x (.head _))
  unfold ab1;cases hs:ab1 xs with
  | nil=>rw [hs,headD_nil] at ih;have lz:Nat.lor x.2.2.2 0=x.2.2.2:=eqb fun i=>(by rw [n3,bz,bof]);rw [headD_cons,mp,<-lz,<-singleton_append];exact ac4 hx ih
  | cons=>rw [hs,headD_cons] at ih;simpa only [headD_cons,mp,singleton_append] using ac4 hx ih
theorem ab2x {c rl p q a b z u v m o r} (h:ab2 c rl p q a b z u v m o=some r):∃ hs,o=some hs/\ab2 c rl p q a b z u v m (some hs)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ab4x {c rl s a b z ka kb kR kz p q o r} (h:k7b_1 c rl s a b z ka kb kR kz p q o=some r):∃ hs,o=some hs/\k7b_1 c rl s a b z ka kb kR kz p q (some hs)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ad0 {R T t k nx r a b o u v hi} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:ab0 (q1 t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 have ht':=ht rfl;unfold ab0 q1 at h;dsimp only at h
 cases e1:Nat.blt hi t.cuts.length
 · rw [e1,bcf] at h;cases e2:Nat.blt hi (t.cuts.length+t.kws.length)
   · rw [e2,bcf] at h
     cases hp1:p5 t.perms (Nat.div (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
     | none=>rw [hp1] at h;cases h
     | some l=>cases hn1:aa8 (toC16 nx) (Nat.mod (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
       | none=>rw [hp1,hn1] at h;cases h
       | some sn=>
        rw [hp1,hn1] at h;simp only [ba] at h;obtain ⟨hl,h0⟩:=h
        have ha:∀ x ∈ p1 r a b (n0 o a b) u v,p0 (x4 l x) sn=true:=by cases hel:l.isEmpty<;>rw [hel] at h0;exact ae.mp h0;cases l with | nil=>exact ae.mp h0 | cons=>cases hel
        have sy:=ae.mp ht'.2.1 l (p6 hp1);have l5:∀ j ∈ l,j<5:=by simp only [x6,ba,ae,bl] at sy;exact sy.1
        rw [<-p2];apply x7 l sy
        have nd:(((p1 r a b (n0 o a b) u v).map (x4 l)).map m4).Nodup:=by
         have hg:∀ kr:LN,(kr.map m4).Nodup->((kr.map (x4 l)).map m4).Nodup:=fun kr=>by induction kr with | nil=>exact fun _=>.nil | cons x _ ih=>intro hd;simp only [mp,nc,mm] at hd ⊢;exact ⟨fun ⟨_,⟨y,hy,rfl⟩,he⟩=>hd.1 ⟨y,hy,x5 l l5 he⟩,ih hd.2⟩
         exact hg _ (p2 ..▸nk)
        exact m0 (a0 nd (by simp only [length_map];exact be hl) fun w hw=>by obtain ⟨_,w1,rfl⟩:=mm.mp hw;obtain ⟨x,hx,rfl⟩:=mm.mp w1;obtain ⟨y,hy,he⟩:=an.mp (ha x hx);exact mm.mpr ⟨y,hy,by rw [be he]⟩).symm (hn sn (aa9 hn1))
   · rw [e2,bct] at h;cases h
 · rw [e1,bct] at h;cases hg:aa8 (toC16 t.cuts) hi with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;exact v0 (ht'.1 ct (aa9 hg)) h
theorem ab2s_ok {R T t k nx pq a b o u v hs hs'} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 pq a b (n0 o a b) u v).Nodup) (h:ab2s (q1 t k nx) pq a b (n0 o a b) u v hs=some hs'):k9 (m4 T) k (o9 pq a b (n0 o a b) u v):=by
 rcases hs with _ | ⟨c0,_ | ⟨c1,_ | ⟨c2,_ | ⟨c3,rest⟩⟩⟩⟩
 · cases h
 · cases h
 · cases h
 · cases h
 · unfold ab2s at h;dsimp only at h
   split at h
   · exact ad0 ht hn nk (ba.mp ‹_›).2
   · split at h
     · exact ad0 ht hn nk (ba.mp ‹_›).2
     · split at h
       · exact ad0 ht hn nk (ba.mp ‹_›).2
       · split at h
         · exact ad0 ht hn nk (ba.mp ‹_›).2
         · cases rest with | nil=>cases h | cons hi _=>dsimp only at h;split at h;exact ad0 ht hn nk ‹_›;cases h
theorem ad2 {R T t k nx s x y kR o u v p q hs ho} (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (ndW:(s.map m4).Nodup) (ho4:o<4) (hpm:(x.1::y.1::(p++q)).Perm s) (hft:(p++q).length+(o8 u+o8 v)<=k) (ha:ac2 t.mts t.xts x) (hb:ac2 t.mts t.xts y) (hkR:ac3 t.mts t.xts kR (p++q)) (hfr:m4 (n0 o x.1 y.1) ∉ s.map m4) (h0:m4 (n0 o x.1 y.1)≠a5) (h1:m4 (n0 o x.1 y.1)≠a6) (hpk:ab4 (q1 t k nx) (s.length - 2) s x y kR p q hs=some ho):k9 (m4 T) k (o9 (p++q) x.1 y.1 (n0 o x.1 y.1) u v):=by
 rcases x with ⟨a,ua,va,ka⟩;rcases y with ⟨b,ub,vb,kb⟩;dsimp only at*
 have ht':=ht rfl;let z:=n0 o a b;let pq:=p++q;let C:=q1 t k nx;let rl:=s.length - 2
 have ndp:=(hpm.map m4).nodup_iff.mpr ndW;simp only [mp,nc,mc,not_or] at ndp
 have nk:(o9 pq a b z u v).Nodup:=nc.mpr ⟨fun m=>hfr ((hpm.map m4).mem_iff.mp (by rcases h6 m with e | h;exact e▸.head _;rcases h6 h with e | h;exact e▸.tail _ (.head _);exact .tail _ (.tail _ h))),j6 u _ _ (j6 v (m4 b) _ ndp.2.2 ndp.2.1) (by cases v;exact ndp.1.2;simp only [b2,it_,mc,not_or];exact ndp.1)⟩
 have rle:rl=pq.length:=by have:=hpm.length_eq;simp only [lc] at this;dsimp only [rl,pq];omega
 have cbr:∀ {m hs' hs'' ex},ac3 t.mts t.xts m (pq++ex)->((pq++ex).map m4).Perm (o9 pq a b z u v)->ab2 C rl p q a b z u v m (some hs')=some hs''->k9 (m4 T) k (o9 pq a b z u v):=by
  intro m hs' hs'' ex hm pm br;unfold ab2 at br
  cases hc:Nat.blt C.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m C.1)
  · simp only [hc,bf,↓reduceIte] at br
    exact ab2s_ok ht hn nk br
  · simp only [bo,bn] at hc;rcases hc with sz | km
    · rw [bl] at sz;simp only [Nat.add_eq] at sz;dsimp only [C,q1,rl,pq] at rle sz;omega
    · exact m0 pm (aa6 ht'.2.2.1 ht'.2.2.2 hm.1 km hm.2)
 have chk:∀ (uz vz:Nat) {hs1 hs2},uz<2^(t.mts.length*t.xts.length)->vz<2^(t.mts.length*t.xts.length)->(∀ i j (_ :i<t.mts.length) (_ :j<t.xts.length),uz.testBit (i*t.xts.length+j)=z.testBit t.mts[i]/\vz.testBit (i*t.xts.length+j)=z.testBit t.xts[j])->k7b_1 C rl s a b z ka kb kR (Nat.xor uz vz) p q (some hs1)=some hs2->k9 (m4 T) k (o9 pq a b z u v):=by
  intro uz vz hs1 hs2 huz hvz hzb h4
  have ns:(Nat.beq z 0||Nat.beq z m5||p0 z s)=false:=by
   cases h:Nat.beq z 0||Nat.beq z m5||p0 z s;rfl
   simp only [bo] at h;rcases h with (e0 | ef) | hs'
   · exact False.elim (h0 (by change m4 z=_;rw [be e0];rfl))
   · exact False.elim (h1 (by change m4 z=_;rw [be ef];exact c6 fun r=>by rw [n1,c3];revert r;decide+kernel))
   · obtain ⟨y,hy,e⟩:=an.mp hs';exact False.elim (hfr (by change m4 z ∈ _;rw [<-be e];exact m3m hy))
  unfold k7b_1 at h4;rw [ns] at h4;simp only [bf,↓reduceIte] at h4
  have kz:ac3 t.mts t.xts (Nat.xor uz vz) [z]:=⟨Nat.xor_lt_two_pow huz hvz,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;obtain ⟨eu,ev⟩:=hzb i j hi hj;rw [n4,eu,ev] at hm;revert hm;cases z.testBit t.mts[i]<;>cases z.testBit t.xts[j]<;>decide⟩
  have ep:∀ u v,((pq++z::b2 u a (b2 v b [])).map m4).Perm (o9 pq a b z u v):=fun u v=>by rw [map_append];refine perm_append_comm.trans ?_;cases u<;>cases v<;>exact .refl _
  obtain ⟨_,g3,c4⟩:=ab2x h4;obtain ⟨_,g2,c3⟩:=ab2x g3;obtain ⟨_,g1,c2⟩:=ab2x g2;obtain ⟨_,_,c1⟩:=ab2x g1
  cases u<;>cases v
  · exact cbr (ac4 hkR kz) (ep false false) c4
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac5 hb);rwa [append_assoc] at h) (ep false true) c3
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac5 ha);rwa [append_assoc] at h) (ep true false) c2
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac4 (ac5 ha) (ac5 hb));rwa [append_assoc] at h) (ep true true) c1
 obtain ⟨_,g3,r4⟩:=ab4x hpk;obtain ⟨_,g2,r3⟩:=ab4x g3;obtain ⟨_,g1,r2⟩:=ab4x g2;obtain ⟨_,_,r1⟩:=ab4x g1
 have au:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1;have av:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
 have bu:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1;have bv:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
 dsimp only at au av bu bv
 rcases b4 ho4 with rfl | rfl | rfl | rfl
 · exact chk (Nat.land ua ub) (Nat.land va vb) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by change _ =(Nat.land a b).testBit _/\_ =(Nat.land a b).testBit _;simp only [n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r1
 · exact chk (Nat.lor ua ub) (Nat.lor va vb) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by change _ =(Nat.lor a b).testBit _/\_ =(Nat.lor a b).testBit _;simp only [n3,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r2
 · exact chk (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb)) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.2.1) (fun i j hi hj=>by change _ =(Nat.xor a (Nat.land a b)).testBit _/\_ =(Nat.xor a (Nat.land a b)).testBit _;simp only [z3,n4,n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r3
 · exact chk (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va)) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.2.1) (fun i j hi hj=>by change _ =(Nat.xor b (Nat.land a b)).testBit _/\_ =(Nat.xor b (Nat.land a b)).testBit _;simp only [z3,n4,n2,bu i j hi hj,au i j hi hj,bv i j hi hj,av i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r4
def ac9 (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,(y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
def ac8 (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,(x.1::y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
theorem ab1n (l:L N4):ab1 l≠[]:=by cases l with | nil=>decide | cons _ tl=>unfold ab1;cases ab1 tl<;>exact cons_ne_nil _ _
theorem ad3 {c:q0} {rl:Nat} {s P Q:LN} {x:N4}:∀ (ws:L N4) (ww p:LN) (pk:Nat) (hs ho:LN),ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab5 c rl s x p ws ww (ab1 ws) pk hs=some ho->∀ w ∈ ws,ac9 c rl s P Q (p++ws.map Prod.fst) x w:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ hw;cases hw
 | cons hd tl ih=>
  intro ww p pk hs ho hw1 hws hkP hgo w hw;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab5 at hgo
   cases st:ab1 tl with | nil=>exact False.elim (ab1n tl st) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st]] at hgo;dsimp only at hgo
    cases pe:ab4 c rl s x hd (Nat.lor pk sf) p q hs with | none=>rw [pe] at hgo;cases hgo | some hs1=>
     rw [pe] at hgo;dsimp only at hgo
     rcases mc.mp hw with rfl | hw
     · exact ⟨p,q,Nat.lor pk sf,hs,hs1,by rw [hq,mp];exact perm_middle.symm,by rw [hq];exact ac4 hkP (by simpa only [st,headD_cons] using ac7 P Q tl htl),pe⟩
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ih q (hd.1::p) (Nat.lor pk hd.2.2.2) hs1 ho hq htl (ac6 (hws hd (.head _)) hkP) (st▸hgo) w hw
       exact ⟨a,b,k,h1,h2,p'.trans (by rw [mp];exact perm_middle.symm),k',e'⟩
theorem ad4 {c:q0} {rl:Nat} {s P Q:LN}:∀ (ws:L N4) (ww p:LN) (pk:Nat) (hs ho:LN),ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab6 c rl s p ws ww (ab1 ws) pk hs=some ho->∀ x ∈ ws,∀ y ∈ ws,x.1≠y.1->ac8 c rl s P Q (p++ws.map Prod.fst) x y\/ac8 c rl s P Q (p++ws.map Prod.fst) y x:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ hx;cases hx
 | cons hd tl ih=>
  intro ww p pk hs ho hw1 hws hkP hgo x hx y hy e;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab6 at hgo
   cases st:ab1 tl with | nil=>exact False.elim (ab1n tl st) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st]] at hgo;dsimp only at hgo
    cases bk0:ab5 c rl s hd p tl q (sf::sfs) pk hs with | none=>rw [bk0] at hgo;cases hgo | some hs1=>
     rw [bk0] at hgo;dsimp only at hgo;have bk:ab5 c rl s hd p tl q (ab1 tl) pk hs=some hs1:=st▸bk0
     have hm:((hd.1::p)++tl.map Prod.fst).Perm (p++(hd::tl).map Prod.fst):=by rw [mp];exact perm_middle.symm
     rcases mc.mp hx with rfl | hx'<;>rcases mc.mp hy with rfl | hy'
     · exact absurd rfl e
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ad3 tl q p pk hs hs1 hq htl hkP bk y hy';exact .inl ⟨a,b,k,h1,h2,(Perm.cons x.1 p').trans hm,k',e'⟩
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ad3 tl q p pk hs hs1 hq htl hkP bk x hx';exact .inr ⟨a,b,k,h1,h2,(Perm.cons y.1 p').trans hm,k',e'⟩
     · exact (ih q (hd.1::p) (Nat.lor pk hd.2.2.2) hs1 ho hq htl (ac6 (hws hd (.head _)) hkP) (st▸hgo) x hx' y hy' e).imp (fun ⟨a,b,k,h1,h2,p',k',e'⟩=>⟨a,b,k,h1,h2,p'.trans hm,k',e'⟩) (fun ⟨a,b,k,h1,h2,p',k',e'⟩=>⟨a,b,k,h1,h2,p'.trans hm,k',e'⟩)
theorem b2p {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 u a (b2 v b r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact .cons _ (.cons _ h)
theorem b2s {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 v b (b2 u a r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact (Perm.swap _ _ _).trans (.cons _ (.cons _ h))
theorem ad5 {R T E t k nx s hs ho} (hB:baseOK T R E=true) (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (h:ab8 (q1 t k nx) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) s hs=some ho):k9 (m4 T) (k+1) (s.map m4):=by
 have b:=o3 hB;unfold ab8 at h;dsimp only at h
 cases pr:p7 s&& !(p0 T s)
 · simp only [pr,bnf,↓reduceIte] at h;cases h
 · simp only [pr,bnt,bf,↓reduceIte] at h;simp only [ba,bn] at pr
   obtain ⟨pw,lt⟩:=p8 pr.1;have ndW:(s.map m4).Nodup:=a2 (pw.imp Nat.ne_of_lt) fun x hx y hy=>o0 (lt x hx) (lt y hy)
   have Tm:m4 T ∉ s.map m4:=fun m=>by obtain ⟨x,hx,e⟩:=mm.mp m;have xt:=o0 (lt x hx) b.1 e;subst xt;have:p0 x s=true:=an.mpr ⟨x,hx,Nat.beq_refl x⟩;rw [pr.2] at this;cases this
   let N:=t.xts.length;let wi:=s.map (ab7 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) (z7 N t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
   have fst:wi.map Prod.fst=s:=by rw [map_map];exact (map_congr_left fun _ _=>rfl).trans (map_id s)
   have hwi:∀ x ∈ wi,ac2 t.mts t.xts x:=fun x hx=>by
    obtain ⟨w,hw,rfl⟩:=mm.mp hx;unfold ab7
    have hu:=aa1 N w t.mts;have q1:aa0 1 2 w (t.xts.map (Nat.pow 2))<2^N:=by simpa only [Nat.mul_one] using aa1 1 w t.xts
    have hv:=z8 N t.mts.length _ q1
    refine ⟨hu,hv,Nat.xor_lt_two_pow hu hv,lt w hw,fun i j hi hj=>?_⟩
    have eu:=aa2 N w t.mts i j hi hj
    have ev:(Nat.mul (aa0 1 2 w (t.xts.map (Nat.pow 2))) (z7 N t.mts.length)).testBit (i*N+j)=w.testBit t.xts[j]:=by rw [z9 N t.mts.length _ q1 i j hi hj];simpa only [Nat.mul_one,Nat.add_zero] using aa2 1 w t.xts j 0 hj Nat.zero_lt_one
    exact ⟨eu,ev,by rw [n4,eu,ev]⟩
   intro k' hk run;cases k' with
   | zero=>exact Tm (run.1.mem_iff.mpr (.head _))
   | succ k'=>
    obtain ⟨a',b',r',d,u,v,hd,hp,_,_,_,fr,_,_,_,tl⟩:=run
    have hpr:=b9 tl _ (.head _);have hl:(a8 d a' b'::b2 u a' (b2 v b' r')).length<=k+1:=Nat.le_trans (c0 tl) (by omega)
    obtain ⟨a,ha,rfl⟩:=mm.mp (hp.mem_iff.mp (.head _));obtain ⟨c,hc,rfl⟩:=mm.mp (hp.mem_iff.mp (.tail _ (.head _)))
    have ac:a≠c:=fun e=>(nc.mp (hp.nodup_iff.mpr ndW)).1 (e▸.head _)
    rw [<-fst] at ha hc;obtain ⟨xa,hxa,ea⟩:=mm.mp ha;obtain ⟨xc,hxc,ec⟩:=mm.mp hc
    have go:∀ {x1 x2:N4} {d' u' v' pW bW kR h1 h2},d'<4->x1 ∈ wi->x2 ∈ wi->m4 (n0 d' x1.1 x2.1)=a8 d (m4 a) (m4 c)->(b2 u' (m4 x1.1) (b2 v' (m4 x2.1) ((pW++bW).map m4))).Perm (b2 u (m4 a) (b2 v (m4 c) r'))->(x1.1::x2.1::(pW++bW)).Perm s->r'.Perm ((pW++bW).map m4)->o8 u'+o8 v'=o8 u+o8 v->ac3 t.mts t.xts kR (pW++bW)->ab4 (q1 t k nx) (s.length - 2) s x1 x2 kR pW bW h1=some h2->False:=fun {x1 x2 d' u' v' pW bW kR h1 h2} hd' hx1 hx2 hW hbp hpm hrp hj hkR hpk=>by
     have ft:(pW++bW).length+(o8 u'+o8 v')<=k:=by have l1:=hrp.length_eq;rw [length_map] at l1;cases u<;>cases v<;>simp only [b2,o8,bf,bct,bcf,it_,if_,lc,l1] at hl hj ⊢<;>omega
     exact m0 (by unfold o9;rw [hW];exact .cons _ hbp) (ad2 ht hn ndW hd' hpm ft (hwi x1 hx1) (hwi x2 hx2) hkR (hW▸fr) (hW▸hpr.1) (hW▸hpr.2) hpk) k' (by omega) tl
    have ⟨ho',h6⟩:∃ ho',ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (0::1::2::3::hs)=some ho':=by cases h6:ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (0::1::2::3::hs) with | none=>rw [h6] at h;cases h | some r=>exact ⟨r,rfl⟩
    rcases ad4 (c:=q1 t k nx) (rl:=s.length - 2) wi s [] 0 (0::1::2::3::hs) ho' fst.symm hwi ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩ h6 xa hxa xc hxc (by rw [ea,ec];exact ac) with ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩ | ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (ea▸ec▸hpm.map m4).symm))
      exact go (u':=u) (v':=v) hd hxa hxc (by rw [ea,ec,n7]) (by rw [ea,ec];exact b2p rp.symm) hpm rp rfl hkR hpk
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (((Perm.swap _ _ _).trans (ea▸ec▸hpm)).map m4).symm))
      exact go (d':=b1 d) (u':=v) (v':=u) (by rcases b4 hd with rfl | rfl | rfl | rfl<;>decide) hxc hxa (by rw [ea,ec,n7];exact (b5 hd _ _).symm) (by rw [ea,ec];exact b2s rp.symm) hpm rp (Nat.add_comm ..) hkR hpk
def ad7 (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN):B:=
 Nat.beq n0 t.cuts.length&&Nat.beq n1 (Nat.add t.cuts.length t.kws.length)&&Nat.beq M t.mts.length&&Nat.beq N t.xts.length&&Nat.beq pn (Nat.pow 2 t.xts.length)&&Nat.beq bm (Nat.sub (Nat.pow 2 t.xts.length) 1)&&Nat.beq rm (z7 t.xts.length t.mts.length)&&Nat.beq am (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)&&(P==t.mts.map (Nat.pow 2))&&(Q==t.xts.map (Nat.pow 2))
def DagCfg (u:B) (R:LN) (T:Nat) (E:L N3) (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (ks:L (L y4)):Prop:=
 baseOK T R E=true/\TabsP u R T t/\n0=t.cuts.length/\n1=t.cuts.length+t.kws.length/\M=t.mts.length/\N=t.xts.length/\pn=Nat.pow 2 t.xts.length/\bm=Nat.sub (Nat.pow 2 t.xts.length) 1/\rm=z7 t.xts.length t.mts.length/\am=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1/\P=t.mts.map (Nat.pow 2)/\Q=t.xts.map (Nat.pow 2)/\cs=toC16 t.cuts/\ks=toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 bm M N pn rm am P Q} (hB:baseOK T R E=true) (ht:TabsP u R T t) (hc:ad7 t n0 n1 bm M N pn rm am P Q=true):DagCfg u R T E t n0 n1 bm M N pn rm am P Q (toC16 t.cuts) (toC16 (t.kws.map mkKwM)):=by
 simp only [ad7,ba,bq] at hc;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpn⟩,hbm⟩,hrm⟩,ham⟩,hP⟩,hQ⟩:=hc
 exact ⟨hB,ht,be h0,be h1,be hM,be hN,be hpn,be hbm,be hrm,be ham,hP,hQ,rfl,rfl⟩
theorem levelStep_fast {u R T E t k nt Wp n0 n1 nl bm M N pn rm am P Q cs ks nx} (hs:LN) (hC:DagCfg u R T E t n0 n1 bm M N pn rm am P Q cs ks) (hI:LevelN u T k nt) (hnl:nl=nt.length) (hnx:nx=toC16 nt) (h:ab9 u T k n0 n1 nl bm pn rm am P Q cs ks t.perms nx Wp hs=true):LevelN u T (k+1) Wp:=fun hu=>by
 subst hu;obtain ⟨hB,ht,e0,e1,_,_,epn,ebm,erm,eam,eP,eQ,ecs,eks⟩:=hC
 subst e0 e1 epn ebm erm eam eP eQ ecs eks hnl hnx;unfold ab9 at h;rw [bta] at h
 have lp:∀ (Ws:L LN) hs,k7b_0 (q1 t k nt) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) Ws hs=true->∀ st ∈ Ws,k9 (m4 T) (k+1) (st.map m4):=fun Ws=>by
  induction Ws with
  | nil=>intro _ _ _ h;cases h
  | cons s _ ih=>intro hs hl st hst;unfold k7b_0 at hl;cases h1:ab8 (q1 t k nt) T _ _ _ _ _ s hs with | none=>rw [h1] at hl;cases hl | some hs'=>rw [h1] at hl;exact (mc.mp hst).elim (·▸ad5 hB ht (hI rfl) h1) (ih hs' hl st)
 exact lp Wp hs h
def ad8 (cs:L LN) (i:Nat):Nat:=match aa8 cs i with | some v=>v | none=>0
def ad9s:Nat->Nat->LN->LN | 0,w,r=>w::r | k+1,w,r=>Nat.mod w 16::ad9s k (Nat.div w 16) r
def ad9:LN->LN | []=>[] | w::ws=>ad9s 15 w (ad9 ws)
def ae0 (v:Nat):Nat->LN->LN | 0,a=>a | n+1,a=>ae0 v n (v::a)
def ae1n:Nat->Nat->LN->Option (Nat×LN) | 0,a,r=>some (a,r) | k+1,a,x::r=>ae1n k (Nat.add x (Nat.mul 16 a)) r | _,_,[]=>none
def ae1 (pl:L LN) (pv:Nat):Nat->LN->LN->LN
 | 0,_,a=>a.reverse | _+1,[],a=>a.reverse
 | n+1,b::bs,a=>
  if Nat.blt b 11 then let h:=ad8 pl b;ae1 pl h n bs (h::a)
  else if Nat.blt b 14 then match bs with | x::r=>let h:=ad8 pl (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x));ae1 pl h n r (h::a) | []=>a.reverse
  else if Nat.beq b 14 then match bs with | r::rs=>if Nat.beq r 15 then match rs with | r0::r1::r2=>ae1 pl pv n r2 (ae0 pv (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) a) | _=>a.reverse else ae1 pl pv n rs (ae0 pv (Nat.add r 2) a) | []=>a.reverse
  else match bs with
  | c::rs=>
   if Nat.blt c 13 then match rs with | b2::r2=>let h:=ad8 pl (Nat.add 59 (Nat.add (Nat.mul 16 c) b2));ae1 pl h n r2 (h::a) | []=>a.reverse
   else match ae1n (if Nat.beq c 13 then 3 else if Nat.beq c 14 then 4 else 6) 0 rs with | some (h,r2)=>ae1 pl h n r2 (h::a) | none=>a.reverse
  | []=>a.reverse
def decHints (pl:L LN) (tk:Nat) (ws:LN):LN:=ae1 pl 0 tk (ad9 ws) []
def fOf (T:Nat) (x:Fin 6->B):B:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def ae2 (T:Nat):Nat:=if T.testBit 0 then T^^^m5 else T
def ae3:L a3:=o1 [0,1,2,3,4,5]
def ae4 (r:a4) (i:Fin 6):B:=c1 r (ae3.getD i.val a5)
theorem ae5:∀ p:a4,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i)=p:=fun p=>by
 unfold PEqualNP.MetaComplexity.tableIndex;rw [Fin.sum_univ_six]
 have hb:∀ k:Nat,(if p.val.testBit k=true then 2^k else 0)=(p.val/2^k%2)*2^k:=fun k=>by
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  rcases m2o (p.val/2^k) with h | h<;>rw [h];simp only [bne_self_eq_false,bf,↓reduceIte,Nat.zero_mul];exact (Nat.one_mul _).symm
 simp only [Fin.val_zero,Fin.val_one,Fin.val_two,show (3:Fin 6).val=3 from rfl,show (4:Fin 6).val=4 from rfl,show (5:Fin 6).val=5 from rfl,hb];have:=p.isLt;omega
theorem ae7 (T:Nat) (r:a4):c1 r (m4 T)=fOf T (ae4 r):=by
 have eq:ae4 r=fun i:Fin 6=>r.val.testBit i.val:=funext ((by decide+kernel:∀ (r:a4) (i:Fin 6),ae4 r i=r.val.testBit i.val) r)
 rw [n1];unfold fOf;rw [eq,ae5 r]
theorem ae8 (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:a4):c1 r ((d8 C.gates ae3).getD i a5)=(C.wires (ofFn (ae4 r))).getD i false:=by
 have hs:ofFn (ae4 r)=ae3.map (c1 r):=by change ofFn (c1 r ∘ fun i:Fin 6=>ae3.getD i.val a5)=_;rw [<-map_ofFn];rfl
 rw [<-f2,f4 _ _ _ (fun g hg=>(h g hg).1),hs];rfl
def ae9 (b0 b1 b2 b3 b4 b5:B):a4:=⟨((bif b0 then 1 else 0)+(bif b1 then 2 else 0)+(bif b2 then 4 else 0)+(bif b3 then 8 else 0)+(bif b4 then 16 else 0)+(bif b5 then 32 else 0))%64,Nat.mod_lt _ (by decide)⟩
theorem af0:∀ (b0 b1 b2 b3 b4 b5:B) (i:Fin 6),ae4 (ae9 b0 b1 b2 b3 b4 b5) i=(match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by decide+kernel
theorem witOK_sound {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C) (heq:((d8 C.gates ae3).getD C.output a5==m4 T)=true):∀ x:Fin 6->B,C.eval (ofFn x)=fOf T x:=fun x=>by
 have hs:ae4 (ae9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))=x:=funext fun i=>by rw [af0];match i with | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
 rw [<-hs];change (C.wires (ofFn (ae4 _))).getD C.output false=_;rw [<-ae8 C h C.output _,eq_of_beq heq,ae7]
def af1 (a b:L B):Prop:=a.length=b.length/\∀ i,a.getD i false=true->b.getD i false=true
def af2 (w:L B) (g:Gate):L B:=w++[g.op.eval (g.inputs.map (w.getD · false))]
theorem af3 {a b:L B} {u v:B} (h:af1 a b) (hv:u=true->v=true):af1 (a++[u]) (b++[v]):=
 ⟨by simp only [length_append,lc,length_nil,h.1],fun i hi=>by
  simp only [gd] at hi ⊢;by_cases hl:i<a.length
  · rw [getElem?_append_left hl] at hi;rw [getElem?_append_left (h.1▸hl)];exact h.2 i (by simpa only [gd] using hi)
  · rw [getElem?_append_right (Nat.le_of_not_lt hl)] at hi;rw [getElem?_append_right (h.1▸Nat.le_of_not_lt hl),<-h.1];cases e:i - a.length with | zero=>rw [e] at hi;exact hv hi | succ=>rw [e] at hi;cases hi⟩
theorem af4 {a b:L B} {g:Gate} (hg:G3 g) (hn:e8 g=false) (h:af1 a b):af1 (af2 a g) (af2 b g):=af3 h fun hv=>by
 simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at hg
 rcases hg with e | e | e<;>rw [e] at hv ⊢
 · simp only [GateOp.eval,ae,mm,id_eq] at hv ⊢;rintro _ ⟨i,hi,rfl⟩;exact h.2 i (hv _ ⟨i,hi,rfl⟩)
 · simp only [GateOp.eval,an,mm,id_eq] at hv ⊢;obtain ⟨_,⟨i,hi,rfl⟩,h1⟩:=hv;exact ⟨_,⟨i,hi,rfl⟩,h.2 i h1⟩
 · simp only [e8,e,Bool.true_eq_false] at hn
theorem af6 (qs:L Gate) (lq:∀ q ∈ qs,G3 q) (h0:qs.countP e8=0):∀ x y,af1 x y->af1 (qs.foldl af2 x) (qs.foldl af2 y):=by
 induction qs with
 | nil=>exact fun _ _ h=>h
 | cons q _ ih=>intro x y h;have hn:e8 q=false:=Bool.eq_false_iff.mpr (countP_eq_zero.mp h0 q (.head _));exact ih (fun r hr=>lq r (.tail _ hr)) (by rw [countP_cons,hn] at h0;exact h0) _ _ (af4 (lq q (.head _)) hn h)
theorem af5 (gs:L Gate) (lg:∀ g ∈ gs,G3 g) (hc:gs.countP e8<=1):
  ∀ a0 a1 a2 a3,af1 a0 a1->af1 a1 a2->af1 a2 a3->af1 (gs.foldl af2 a0) (gs.foldl af2 a1)\/af1 (gs.foldl af2 a2) (gs.foldl af2 a3):=by
 induction gs with
 | nil=>exact fun _ _ _ _ h _ _=>.inl h
 | cons g gs ih=>
  intro a0 a1 a2 a3 h01 h12 h23;have g0:=lg g (.head _);have lt:=fun q hq=>lg q (.tail _ hq)
  cases hn:e8 g
  · exact ih lt (by rw [countP_cons,hn] at hc;exact hc) _ _ _ _ (af4 g0 hn h01) (af4 g0 hn h12) (af4 g0 hn h23)
  · have hz:gs.countP e8=0:=by rw [countP_cons,hn] at hc;simp only [↓reduceIte] at hc;omega
    have e:g.op=GateOp.not:=by cases ho:g.op<;>simp only [e8,ho] at hn<;>first | rfl | cases hn
    cases v1:g.op.eval (g.inputs.map (a1.getD · false))
    · right;refine af6 gs lt hz _ _ (af3 h23 fun v2=>False.elim ?_)
      rw [e] at v1 v2;cases hin:g.inputs with | nil=>rw [hin] at v1;cases v1 | cons i _=>simp only [hin,mp,headD_cons,GateOp.eval,bn,Bool.not_eq_false'] at v1 v2;rw [h12.2 i v1] at v2;cases v2
    · exact .inl (af6 gs lt hz _ _ (af3 h01 fun _=>v1))
theorem g6 (gs:L Gate) (w:L a3) (lg:∀ g ∈ gs,F2 g) {rt p bk} (hp:g4 rt p bk) (hw:∀ v ∈ w,g2 bk (h8 v)):
  ∃ q bk',q<=p+gs.countP (!e8 ·)/\g4 rt q bk'/\∀ v ∈ d8 gs w,g2 bk' (h8 v):=by
 induction gs generalizing w p bk with
 | nil=>exact ⟨p,bk,Nat.le_add_right ..,hp,hw⟩
 | cons g gs ih=>
  have gg:∀ i,g2 bk (h8 (w.getD i a5)):=fun i=>by rw [gd];cases h:w[i]? with | none=>exact .inr (.inl ⟨false,funext c2⟩) | some a=>exact hw a (mem_of_getElem? h)
  have st:∃ q0 b0,q0<=p+(if e8 g then 0 else 1)/\g4 rt q0 b0/\g2 b0 (h8 (d7 w g))/\∀ v,g2 bk v->g2 b0 v:=by
   obtain ⟨o,l⟩:=g;obtain ⟨ho,hl⟩:=lg ⟨o,l⟩ (.head _);simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at ho
   have pr (d:B):∃ q0 b0,q0<=p+1/\g4 rt q0 b0/\g2 b0 (h8 ((l.map (w.getD · a5)).foldr (d4 d) (if d then a5 else a6)))/\∀ v,g2 bk v->g2 b0 v:=by
    have un (v:a3):d4 d v (if d then a5 else a6)=v:=c6 fun i=>by cases d<;>simp only [bf,if_,it_,d5,c3,c2,bat,bof]
    match l with
    | []=>exact ⟨p,bk,by omega,hp,.inr (.inl ⟨!d,funext fun i=>by cases d;exact c3 i;exact c2 i⟩),fun _ h=>h⟩
    | [i]=>simp only [mp,map_nil,foldr_cons,foldr_nil,un];exact ⟨p,bk,by omega,hp,gg i,fun _ h=>h⟩
    | [i,j]=>simp only [mp,map_nil,foldr_cons,foldr_nil,un];exact ⟨p+1,_,Nat.le_refl _,⟨d,bk,_,_,hp,gg i,gg j,rfl⟩,by rw [show h8 (d4 d (w.getD i a5) (w.getD j a5))=f7 d (h8 (w.getD i a5)) (h8 (w.getD j a5)) from funext fun r=>by simp only [h8,d5,f7];cases d<;>rfl];exact .inl (.head _),fun _=>h3 _⟩
    | _::_::_::_=>simp only [lc] at hl;omega
   rcases ho with rfl | rfl | rfl;exact pr false;exact pr true
   refine ⟨p,bk,Nat.le_refl _,hp,?_,fun _ h=>h⟩
   cases l with | nil=>exact .inr (.inl ⟨true,funext fun i=>by change c1 i (a7 a5)=true;rw [c4,c2];rfl⟩) | cons i _=>rw [show h8 (d7 w ⟨.not,i::_⟩)=f6 (h8 (w.getD i a5)) from funext fun r=>c4 r _];exact h1 (gg i)
  obtain ⟨q0,b0,hq0,hp0,hz,inc⟩:=st
  obtain ⟨q,bk',hq,hp',fin⟩:=ih (w++[d7 w g]) (fun a ha=>lg a (.tail _ ha)) hp0 fun v hv=>(ma.mp hv).elim (fun h=>inc _ (hw v h)) (ms.mp ·▸hz)
  exact ⟨q,bk',by rw [countP_cons];cases hn:e8 g<;>simp only [hn,bnt,bnf,bf,it_,if_] at hq0 ⊢<;>omega,hp',fin⟩
def af9 (T p0 p1 p2 p3:Nat):B:=Nat.blt p0 64&&Nat.blt p1 64&&Nat.blt p2 64&&Nat.blt p3 64&&Nat.beq (Nat.land p0 p1) p0&&Nat.beq (Nat.land p1 p2) p1&&Nat.beq (Nat.land p2 p3) p2&&T.testBit p0&& !(T.testBit p1)&&T.testBit p2&& !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (ae2 T) Tp=true) (hnm:af9 T p0 p1 p2 p3=true) (_ :baseOK Tp [0,1,2,3,4,5] E=true) (hf:LowN true [0,1,2,3,4,5] Tp (V - 2)) {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt:t<V):False:=by
 have teq:(if T.testBit 0 then T^^^m5 else T)=Tp:=be hTp
 simp only [af9,ba,bl,bn] at hnm
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01⟩,h12⟩,h23⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
 obtain ⟨C,lg,hs,cor⟩:=h;change C.gates.length<=t at hs
 have lei:∀ (p q:Nat),Nat.beq (Nat.land p q) p=true->af1 (ofFn fun j:Fin 6=>p.testBit j) (ofFn fun j:Fin 6=>q.testBit j):=fun p q hle=>
  ⟨by simp only [length_ofFn],fun i hi=>by simp only [gd,List.getElem?_ofFn] at hi ⊢;split at hi;rename_i hl;simp only [hl,↓reduceDIte,Option.getD_some] at hi ⊢;have he:=congrArg (·.testBit i) (be hle);rw [n2,hi,bta] at he;exact he;cases hi⟩
 have n2c:2<=C.gates.countP e8:=Classical.byContradiction fun h2=>by
  have eb:∀ p (hp:p<64),(C.gates.foldl af2 (ofFn fun i:Fin 6=>p.testBit i)).getD C.output false=T.testBit p:=fun p hp=>by change C.eval _ =_;rw [cor];unfold fOf;have:=ae5 ⟨p,hp⟩;simp only at this;rw [this]
  rcases af5 C.gates (fun g hg=>(lg g hg).1) (by omega) _ _ _ _ (lei p0 p1 h01) (lei p1 p2 h12) (lei p2 p3 h23) with hm | hm
  · have h1:=hm.2 C.output ((eb p0 hp0).trans ht0);rw [eb p1 hp1,ht1] at h1;cases h1
  · have h1:=hm.2 C.output ((eb p2 hp2).trans ht2);rw [eb p3 hp3,ht3] at h1;cases h1
 have sm:∀ gs:L Gate,gs.countP e8+gs.countP (!e8 ·)=gs.length:=fun gs=>by induction gs with | nil=>rfl | cons g _ ih=>rw [countP_cons,countP_cons];cases e8 g<;>simp only [bf,bnf,bnt,it_,if_,lc]<;>omega
 have hsp:=sm C.gates;have g0':g4 (ae3.map h8) 0 (ae3.map h8):=rfl
 obtain ⟨q,bk,hq,bt,all⟩:=g6 C.gates ae3 lg g0' fun v hv=>.inl (m3m hv)
 have hT:g2 bk (h8 (m4 T)):=by
  rw [<-show (d8 C.gates ae3).getD C.output a5=m4 T from BitVec.eq_of_getLsbD_eq fun j hj=>(ae8 C lg C.output ⟨j,hj⟩).trans ((cor (ae4 ⟨j,hj⟩)).trans (ae7 T ⟨j,hj⟩).symm),gd]
  cases h:(d8 C.gates ae3)[C.output]? with | none=>exact .inr (.inl ⟨false,funext c2⟩) | some a=>exact all a (mem_of_getElem? h)
 have hit:g2 bk (h8 (m4 Tp)):=by
  rw [<-teq];cases hb0:T.testBit 0
  · exact hT
  · rw [show h8 (m4 (if true=true then T^^^m5 else T))=f6 (h8 (m4 T)) from funext fun r=>by change c1 r (m4 (T^^^m5))= !(c1 r (m4 T));rw [n1,n1,Nat.testBit_xor,show m5.testBit r.val=true by revert r;decide+kernel];cases T.testBit r.val<;>rfl];exact h1 hT
 have:=hf rfl q bk bt hit;omega
end

namespace Packed
def bt (v i:Nat):Bool:=Nat.testBit v i
abbrev BS:=Nat×Nat×List Nat
def rf (s:BS):BS:=if 30≤s.2.1 then s else match s.2.2 with | []=>s | w::ws=>(s.1+(w<<<s.2.1),s.2.1+72,ws)
def adv (s:BS) (n:Nat):BS:=(s.1>>>n,s.2.1-n,s.2.2)
def rH (c:Nat→Nat×Nat):Nat→Nat→BS→List Nat→List Nat
 | 0,_,_,a=>a.reverse
 | n+1,f,inp,a=>
  let s:=rf inp;let p:=c s.1;let b:=s.1>>>p.2
  if p.1=65536 then rH c n f (adv s (p.2+14)) ((b&&&16383)::a)
  else if p.1=65537 then rH c n (f+1) (adv s p.2) (f::a)
  else if p.1=65538 then rH c n f (adv s (p.2+4)) (ae0 (a.headD 0) ((b&&&15)+4) a)
  else if p.1=65539 then let h:=a.headD 0;rH c n f (adv s p.2) (h::h::a)
  else if p.1=65540 then let h:=a.headD 0;rH c n f (adv s p.2) (h::h::h::a)
  else if p.1=65541 then rH c n f (adv s (p.2+4)) ((f-1-(b&&&15))::a)
  else if p.1=65542 then rH c n f (adv s (p.2+7)) ((f-1-(b&&&127))::a)
  else if p.1=65543 then rH c n f (adv s (p.2+10)) ((f-1-(b&&&1023))::a)
  else if p.1=65544 then rH c n (f+2) (adv s p.2) ((f+1)::f::a)
  else rH c n f (adv s p.2) (p.1::a)
def hints (c:Nat→Nat×Nat) (o f:Nat) (d:List Nat):List Nat:=rH c o f (0,0,d) []
def rSt (ws:List (List Nat)) (w:Nat):Nat→BS→List Nat→List Nat×BS
 | 0,st,a=>(a.reverse,st)
 | n+1,st,a=>
  let s:=rf st
  if s.1%2=0 then rSt ws w n (adv s 7) (ad8 ws ((s.1>>>1)&&&63)::a)
  else rSt ws w n (adv s (w+1)) (ad8 ws ((s.1>>>1)&&&((1<<<w)-1))::a)
def mW:List Nat→Nat→List Nat | [],_=>[] | a::as,m=>if m%2=1 then a::mW as (m>>>1) else mW as (m>>>1)
def iW (v:Nat):List Nat→List Nat | []=>[v] | w::ws=>if Nat.ble v w then v::w::ws else w::iW v ws
def gW:List Nat→List Nat→List Nat | [],t=>t | v::vs,t=>iW v (gW vs t)
def rSs (rs:List Nat) (ws:List (List Nat)) (w nw:Nat):Nat→BS→List (List Nat)
 | 0,_=>[]
 | n+1,st=>let s:=rf st;let p:=rSt ws w ((s.1>>>nw)&&&15) (adv s (nw+4)) [];gW (mW rs s.1) p.1::rSs rs ws w nw n p.2
def states (rs:List Nat) (ws:List (List Nat)) (w n:Nat) (d:List Nat):List (List Nat):=rSs rs ws w rs.length n (0,0,d)
end Packed
open Packed
def g_bank:List (List Nat):=toC16 [0xaaaaaaaa00000000,0xf0f00000f0f00000,0xffaaffaaffaaffaa,0xffaaffaaff00ff00,0x3333333300000000,0xffff0000,0xff000000ff000000,0xaaaaaaaa,0xffaaffaa00000000,0xa0aaaaa0a0aaaaa,0xa0a0a0a0a0a0a0a0,0xffccffccffccffcc,0xcccccccceeeeeeee,0xffffffffff00ff00,0xf0f00000f0f0000,0xa0a0a0a0a0a0a0a,0xeeeeeeeeeeeeeeee,0xffaaffaa,0xaa00aa00aa00aa,0x5555555500000000,0xeeeeeeeecccccccc,0x88888888aaaaaaaa,0xff00ff00,0xffffffffcccccccc,0xf0affaa0f0affaa,0x55005500ff00ff00,0xffaa0000ffaa0000,0x2222222200000000,0xf5f50000f5f50000,0xffff000000000000,0xf000f000f000f00,0x2222222222222222,0xffffffffff000000,0xaaaaaaaa0000aaaa,0xaaaa0000aaaa0000,0xccccccccffeeffee,0xff000000ff00,0xffffffffaaaaaaaa,0xeeeeeeee00000000,0xff00ff00000000,0x55550000ffff0000,0xaaaaaaaa00aa00aa,0x55555555aaaaaaaa,0xaaaaaaaa88888888,0xff000000ff0000,0xcccc0000cccc0000,0xf000f000f000f000,0xffffccccffffcccc,0xc0c0c0c0c0c0c0c0,0xff22ff22ff00ff00,0x3300330033003300,0x3333000033330000,0xffaaffaaff00ffaa,0xff33ff33ff00ff00,0xffeeffeeff00ff00,0xaa00aa,0xaaaa0000ffff0000,0xcc000000cc000000,0xcccc0000ffff0000,0xccccccccffffcccc,0xffff0000ff000000,0xa0a0aaaaa0a0aaaa,0xfafafafafafafafa,0xffffaaaaffffaaaa,0xff0affaaff0affaa,0x8888888888888888,0xff00ff0000000000,0xaaaaaaaaaa00aa00,0xee00ee00ee00ee,0x550000ffff0000,0xaa00aa00000000,0xffaaaaaaffaaaaaa,0xffaaffaa0000ffaa,0x5f5f00005f5f0000,0x33003300000000,0xc0c0c0c0c0c0c0c,0xe0eeeee0e0eeeee,0xf5f55555f0f00000,0xffffffff55550000,0x4444444444444444,0xf0a0f0a0f0a0f0a0,0x5544554455445544,0xeeeeeeee,0xff00ff00ffaaffaa,0xaa00aa00aa00aa00,0xccccccccffccffcc,0xcc00cc00ee00ee,0x5555000055550000,0xfcfcfcfcfcfcfcfc,0xf0f0f000f0f0f0,0xffffffff00aa00aa,0xeeeeaaaaeeeeaaaa,0xffccccccffcccccc,0xffccffcc00000000,0xffaa0000ff000000,0xf0a0f0a0f0a0f0a,0xccccffccccccffcc,0xaaaaffff00000000,0xfff0f0f0fff0f0f0,0xf000f000f000f0,0xf0f0c0c0f0f0c0c0,0xfcfcccccfcfccccc,0xa0aaaaa00000000,0xff000000ffff0000,0xcccccccccceeccee,0x3333333333003300,0x5555555544444444,0xffffff00ffffff00,0xf8f8f8f8f8f8f8f8,0xc8c8c8c8c8c8c8c8,0xceceeeeececeeeee,0xeeeecccceeeecccc,0xff55ff55ff00ff00,0xeaeaeaeaeaeaeaea,0xffff000055550000,0xcceecceecceeccee,0xeeeeeeeecccceeee,0xff55ff5500000000,0xfffff0f0fffff0f0,0xff88ff88ffaaffaa,0xffccffccffeeffee,0xbbbbbbbbaaaaaaaa,0xaaaaaaaaaaaa,0xf0000000f0000000,0xfcccfcccfcccfccc,0xffcc0000ffcc0000,0xffccffcc,0xcccccc00cccccc,0xc0f0c0f0c0f0c0f0,0x11110000ffff0000,0xff22ff22ff22ff22,0xaaaa000000000000,0xcc00cc00cc00cc00,0x5500550055005500,0x11001100ff00ff00,0xaaaa0000,0xffffffffffccffcc,0xaa88aa88aa88aa88,0xf0affaa00000000,0xeeeeeeee0000eeee,0xff00ff00cc00cc,0xcccccccc44444444,0xfc00fc00fc00fc00,0xffaaaaaaff000000,0xffaa0000,0xf5f5555500000000,0xddccddccffccffcc,0xff550000ff550000,0xffaa000000000000,0xa0aaaaa,0xaaaaaa00aaaaaa,0x3f003f003f003f00,0xf0f00000f0f0,0x202222202022222,0xe0e0e0e0e0e0e0e0,0x5555555555005500,0xee00ee00cc00cc,0xffeeffeeffeeffee,0xaaaaaaaaffaaffaa,0xc0c00000c0c00000,0xf5f00000fff00000,0xf0f50000f0f50000,0xffaaffaaff000000,0xe0e0e0e0e0e0e0e,0x55005500ffaaffaa,0xffaa0000ffaa,0xffeeffeeffccffcc,0x88888888aaaa8888,0xffffff00ff00ff00,0x22222222,0xddccddccddccddcc,0xffeeffeecccccccc,0xf00ff000f00ff00,0xf300f300f300f300,0x3333222233332222,0xf0a00000f0a00000,0xffffffff0a0aaaaa,0xcccccccceeeecccc,0xffeeffee00000000,0xff00ff00ffffff00,0xdd00dd00ff00ff00,0xcc00cc00ff00ff00,0x22002200220022,0xffffcccccccccccc,0xaa00aa00aaaaaaaa,0xff00ff00aa00aa,0x30f0f0f030f0f0f0,0xfdfdccccfdfdcccc,0xa00aa000a00aa,0xffaaffaaff88ff88,0xffffffffaaaa0000,0xeeaaaaaaeeaaaaaa,0xf0000000f000000,0xff333333ff000000,0x55005500000000,0xaaaaaaaaffffaaaa,0xccccccccceceeeee,0xff0affaaff00ff00,0xeeee0000eeee0000,0xffaaff00ffaaff00,0xccc0c0c0ccc0c0c0,0xff00f000ff00f000,0x88aa88aa88aa88aa,0xa8a88888a8a88888,0x8888aaaa8888aaaa,0xffffffffff550000,0xf0affaa,0xaaaaaaaaaa000000,0x3322332200000000,0xa0a0a0a0ffa0ffa0,0xf5a0f5a0ffa0ffa0,0xffaaff00ff00ff00,0xff00ff0055005500,0x1111111100000000,0xffccffcccccccccc,0xaa00aaaaaaaaaa,0xccffccffcccccccc,0xc0ccc0ccc0ccc0cc,0xfcfc0000fcfc0000,0xf0f000f0f0f000f0,0xdddd0000ffff0000,0xffaaffaa55005500,0xeeee0000cccc0000,0xf0fffff0a0aaaaa,0xff00ffff00ff00,0xff55ff00ff55ff00,0x5555ffff00000000,0xfffffffff5f50000,0xeeeeeeee44444444,0x55005500ff005500,0xffff0000cccc0000,0xa0a00000a0a00000,0x3322332233223322,0xc0c0ccccc0c0cccc,0xff00cc00ff00cc00,0xffaafaaaffaafaaa,0xf0a0ffaaf0a0ffaa,0xffaaffaaffaa,0xffa0ffaaffa0ffaa,0xaaaa888888888888,0x33330000,0xa0a00000a0a0000,0x3322332233003300,0xaaffaaffaaaaaaaa,0xa0a0a0a0f0f0f0f0,0xddddddddcccccccc,0xc000c000c000c000,0xc0ccccc0c0ccccc,0xf3f30000f3f30000,0xcc00ff00cc00ff00,0xffcc0000ffcc,0xbbaabbaabbaabbaa,0x3333333333000000,0xffaaffaacc88cc88,0xff550000ffff0000,0xffeeffee,0x2222222200002222,0xeeeecccc00000000,0xaa000000aa0000,0xf5f5f5f5f0f0f0f0,0x3333000000000000,0xc0000000c0000000,0xf0ff0000f0ff0000,0x5050505050505050,0x3f3f00003f3f0000,0xfff00000fff0000,0xff003300ff003300,0xc4c4c4c4c4c4c4c4,0xcccc0000cccc,0xfff0fff0fff0fff0,0xff0f0000ff0f0000,0xfdfddddd00000000,0xaaffaa,0xddccddccffeeffee,0xf0f0f0f0a0a0a0a0,0xeecceecceecceecc,0xf0a00000f0a0000,0xcc88cc88ffaaffaa,0x88008800aa00aa,0xffffffff33330000,0x3333333322222222,0x2222aaaa0000aaaa,0xeaeeeaeeeaeeeaee,0xfcf0f0f0fcf0f0f0,0xf000ff00f000ff00,0xff000f00ff000f00,0xfff00000fff00000,0xcfcccfcccfcccfcc,0xf8f8c8c8f8f8c8c8,0xf0f0f000f0f0f000,0xccffccccccffcccc,0xf4f4f4f4f4f4f4f4,0xffff0c0cffff0c0c,0xfffffffffff00000,0xf1f10000f1f10000,0xeeee0000,0xcc00cc00ff00cc,0xccccccccffeecccc,0xa0a0a0a000a000a0,0xf0f0f0f0a0a0a0a,0xffffffffffcc0000,0x55555555ffff0000,0xff330000ff000000,0xfdfdddddcccccccc,0x44444444eeeeeeee,0xffffff00000000,0xaa00aa00880088,0xcccceeeeeeeeeeee,0xeeeecccccccccccc,0xffffffffffaaffaa,0x55555555ff00ff00,0xaa00aa00,0x5f5f55550f0f0000,0xccccffff00000000,0xffff5555ffff0000,0xeeee0000ffff0000,0xffffffffeeeeeeee,0xffffffffaa00aa00,0xc0c00000c0c0000,0xfcfcfc00fcfcfc,0x3300000033000000,0xfff0ccc0fff0ccc,0xf3f03300f3f03300,0xffff3300ffff3300,0xff0cff0cff0cff0c,0xff0affaaff000000,0xaaaaaaaaa0a00000,0xfdfdcccc00000000,0xa0a00000ffa00000,0xceceeeeecccccccc,0xfff5ff00fff5ff00,0xcccccccc00440044,0xaaffaa00aaffaa,0xffaaffaa00aa00aa,0xffff0000ff550000,0xffeeffccff00ff00,0xa0a00000f0f00000,0xffaa0000ffff0000,0x55555555aaaa0000,0xffccffcc0000ffcc,0xdddddddd00000000,0xff0000,0xaaaaaaaaff00ff00,0xcceecceecccccccc,0xffffffff55005500,0x55445544ffccffcc,0xf0f0ffffa0a0aaaa,0xffccffcc55445544,0xffcc0000ffff0000,0xf5f5f0f0f5f5f0f0,0xa0a0f0f0a0a0f0f0,0x3f00ff003f00ff00,0xf0303030f0303030,0xccccccc0ccccccc,0xccc0ccc0ccc0ccc,0xff00aa00ff00aa00,0xff00aa00ff00aa,0xf0fff0f0f0fff0f0,0xf000f0f0f000f0f0,0xf4f44444f4f44444,0x3333330033333300,0xf5f5c4c4f5f5c4c4,0xffff0000ffff00,0xff33ff00ff33ff00,0xafaaaaaaafaaaaaa,0xfdfcccccfffccccc,0xffaaffaa0000ff00,0xff0affaa,0xa0affff00000000,0xff22ff2200000000,0x330033ff00ff00,0xf0f50055f0f00000,0xffff000000550000,0xaa88aa88aaaaaaaa,0xffccffccffffffcc,0x99999999aaaaaaaa,0xffeeffeeffccffee,0xe0e0eeeee0e0eeee,0x7777000055550000,0x7700770055005500,0x2222000022220000,0xaa00aa0000000000,0xaaaaaaaaaa88aa88,0x3300330000000000,0xddddccccffffcccc,0xf5f00000f5f0000,0xaaaaaaaa8888aaaa,0xaabbaabb00000000,0xffff0000aaaa0000,0xaa22aa22aa00aa00,0xff00ff00cc00cc00,0xc0ccccccc0cccccc,0x2a2a2a2a2a2a2a2a,0x5500000055000000,0x3030303030303030,0xffccaa88ffccaa88,0x300030003000300,0xbbbbaaaabbbbaaaa,0xf3f3f0f0f3f3f0f0,0x3333303033333030,0xf888f888f888f888,0xc8fac8fac8fac8fa,0xf0f0c0c0f0f0c0c,0x330000003300,0xf3f0f3f0f3f0f3f0,0xfff00000fff0,0x33000000330000,0xcc00cc00cc00cc,0x550000005500,0xbbaaaaaabbaaaaaa,0xbbaabbaaffaaffaa,0xf1f00000fff00000,0x6666666644444444,0xf5a00000ffa00000,0xceceeeee00000000,0xff02ff22ff02ff22,0xf1f11111f0f00000,0xff22ff22ff00ff22,0x55555555ffaaffaa,0x55005500aa00aa,0xffffffff000a00aa,0x5555555555000000,0x5544ffcc5544ffcc,0xeeeeee00cccccc,0x7744774455445544,0x77227722ff00ff00,0xa0f0a0f000f000f0,0xaaaaaaaaffff0000,0xddddddddeeeeeeee,0xff22ffaaff00ffaa,0xb0bbbbb0a0aaaaa,0xececeeeeececeeee,0xf5f55555f5f05500,0xa0aaaaa0f0faaaa,0xeeeeeeeeeeee,0x7777555500000000,0x55000000ff0000,0xffffffffffaa0000,0xaaaa00aaaaaa,0xaa00aaffff00aa,0xaa00aa000000aa,0x3333333311110000,0x7777333355550000,0xf5f0f5f0fff0fff0,0x8888888888aa88aa,0xa0a00000f0f0000,0x8888aaaaaaaaaaaa,0x88880000aaaa0000,0x4444444455554444,0xaaaaaa0000aaaa,0xee00ee00ee00ee00,0x55ff55ff00000000,0xeeeaeaeaeeeaeaea,0xfaf0faf0faf0faf0,0xc000ff00c000ff00,0xc0cc0000c0cc0000,0xaf00af00af00af00,0x2222aaaa2222aaaa,0x3300ff003300ff00,0xcccc00cccccc00cc,0xf3000000f3000000,0x303000003030000,0xf0c0f0c0f0c0f0c,0x7777444477774444,0xf444f444f444f444,0xa0afafa0a0afafa,0x3b0a3b0a3b0a3b0a,0xffff00ccffff00cc,0xff330000ff330000,0xff00ffccff00ffcc,0xff0fff00ff0fff00,0xffff0f00ffff0f00,0x300ff000300ff00,0xffeeeeeeffeeeeee,0xa0fffff00000000,0xdd88dd88ffaaffaa,0xf5f555550a0aaaaa,0x202333300000000,0xf7f73333f5f50000,0x55aa55aaff00ff00,0x88cc88cc00cc00cc,0xcc33cc33ff00ff00,0xcccccc00eeeeee,0xcfceffeecfceffee,0x302332203023322,0xf0f5005500000000,0xffeeffeeccccffee,0xffee0000cccc0000,0xe0e0c0c0e0e0c0c0,0xcccccccccc44cc44,0xf5f50000f0f00000,0xffceffeeffceffee,0xf5f55555f4f44444,0xf5f55555c4c44444,0xce00ee00ce00ee,0xa0a0000ffff0000,0xeeeeeeeeeecccccc,0xee00ee00cc00ee,0xff88ff88ffaaff88,0x1f1f00001f1f0000,0x5500ff00ff00ff00,0xaaaaaa00000000,0x88aa88aaaaaaaaaa,0x88aa88aa88888888,0xcc00cc00ee00ee00,0xaaaaaa,0xffeeccccffeecccc,0x33bb33bb00aa00aa,0xff55ff55cc44cc44,0xaaaaaaaa88aa88aa,0x5500550077007700,0x2233223300000000,0xffaaff00,0x2222333300000000,0xaa00aa22aa22aa,0xffaaffff00000000,0xff55ff55ffaaffaa,0xbb00bb00aa00aa,0x5f0055005f005500,0x22aa22aa00aa00aa,0xffffffff11110000,0xff55ff55ff44ff44,0xcccccccceecceecc,0xeeeeeeeecceeccee,0xeeeeeeeeeecceecc,0xaa00aa00ff00aa,0xaaaa0000ffaa0000,0xffffffff22222222,0x2222222200220022,0xaaffaaff00000000,0xffffffff33003300,0xccffccff00000000,0x55ff55ff00aa00aa,0xffaaffaaaaaaaaaa,0xffffaaaaaaaaaaaa,0xaa00aa00ff00ff00,0x33003300,0xccc00000ccc00000,0xf0a0a0a0f0a0a0a0,0x2e2e2a2a2e2e2a2a,0xe2e2eaeae2e2eaea,0xf300ff00f300ff00,0xc000ccccc000cccc,0xa0f0f0f0a0f0f0f0,0x222a2a2a222a2a2a,0xfa00fa00fa00fa00,0xeaaaeaaaeaaaeaaa,0x3f0000003f000000,0xc0000000c000000,0xafaaafaaafaaafaa,0xcc0c0c0ccc0c0c0c,0x3300220033002200,0x33002200330022,0xcccc8888cccc8888,0xffcceeccffcceecc,0xf0fff0faf0fff0fa,0xffccf0c0ffccf0c0,0xafafaaaaafafaaaa,0xf8f88888f8f88888,0x8888f8f88888f8f8,0xf4f4c4c4f4f4c4c4,0x4444f4f44444f4f4,0xfafac8c8fafac8c8,0xc8c8fafac8c8fafa,0x3b3b0a0a3b3b0a0a,0xc0cff0c0c0cff0c,0xff0c0c0cff0c0c0c,0xfcfc0000fcfc,0xff000c00ff000c00,0xc00ff000c00ff00,0xccffcc00ccffcc,0xeafaeafaeafaeafa,0x2a0a2a0a2a0a2a0a,0xaaaa8888aaaa8888,0x5555444455554444,0xa0a2a2a0a0a2a2a,0xffcccc00ffcccc,0xff00cc00ff00cc,0xfaaafaaafaaafaaa,0xaaa0aaa0aaa0aaa,0xa888a888a888a888,0x5444544454445444,0xf0f0fff0f0f0fff0,0xf0fff000f0fff0,0xfafaaaaafafaaaaa,0x5454444454544444,0xfff0ff00fff0ff00,0xf0f0ff00f0f0ff00,0xccccddccccccddcc,0xfc00ff00fc00ff00,0xcccccfcccccccfcc,0xffeeaaaaffeeaaaa,0xfcffccccfcffcccc,0xf0000000f00,0xfffafafafffafafa,0xffaaffaaf0a00000,0x55544444fffccccc,0xa0affaa000affaa,0xeeeeeeeee4e40000,0xe4e4e4e4e4e4e4e4,0xfcfdccdd00000000,0xcccccccccfceffee,0xa0aaaaa0a000000,0xf5f55555f5000000,0x3333333331310000,0xeeeeeeee4444eeee,0xf0effee0f0effee,0x110000ffff0000,0xffeeffee0000ffee,0xffee0000ff000000,0xf1f0f1f0fff0fff0,0xffeeeeeeff000000,0xe00ee000e00ee,0x44444444eeee4444,0xff22ff220000ff22,0xff220000ff000000,0xff222222ff000000,0xfdfdddddf0f00000,0xeca0eca0ffa0ffa0,0xffaaffaa55aa55aa,0x3322332211001100,0x3322ffaa0000ffaa,0xffffffff0f0affaa,0xffaa00aaffaa,0xccdd0000ffff0000,0xcccccc00eeffee,0xffeecccc00000000,0xffeecccccccccccc,0xff773333ff550000,0xdd88dd88ff00ff00,0xaaffaa0000ff00,0xcc88cc88ff00ff00,0xffee0000ffcc0000,0xffeeaaaaffcc0000,0xffeeeeeeffcccccc,0xddddddddaaaaaaaa,0xfff5ff55fff0ff00,0xf5f45544f5f45544,0xfff5ff5500000000,0x3302332233023322,0xff0affaa00000000,0xccccccccffceffee,0xa0aaaaaffffaaaa,0xa0aaaaa0000aaaa,0xcccecceeccceccee,0xa0a00000aaaaaaaa,0xf5f50000ffff0000,0x3333333302022222,0xccccccccc4c44444,0xff00ff00ff0affaa,0xfff5ff55ff00ff00,0xf5f55555f5005500,0xff0affaaff00ffaa,0xececeeee00000000,0xa0a00000ffff0000,0xeeeeee00eeeeee,0xee00eeeeeeeeee,0xeeeeeeee00ee00ee,0xee00ee00000000,0xeeeeeeeeee00ee00,0xeeeeeeeeffffeeee,0x22002200000000,0x222222222222,0x2222222222002200,0x22222222ffff2222,0xf5a0f5a0f5a0f5a0,0x33333300000000,0xffaaffaaffffffaa,0x550055ff00ff00,0xcceeccee00000000,0xff55ff5500aa00aa,0x5555555500aa00aa,0xcceecceeeeeeeeee,0xcceecceeccccccee,0xee00cc00ee00cc,0xe0e0c0c0e0e0c0c,0xf0f00000f5f50000,0xaaaa0000aa000000,0xffffaaaa55550000,0x1111000033330000,0xaaaa2222aaaa,0xeecceecccccccccc,0xaa00aaff00ff00,0xbbbbaaaa33330000,0xffeeccccffcccccc,0xaa00aa00aa,0xffffffff8888aaaa,0xff33ff00,0x5555555533330000,0xcccccccc44ee44ee,0xccccccccee44ee44,0xcccccccc00ee00ee,0xcccccccccceeeeee,0x5500ff000000ff00,0xaa88aa88ffccffcc,0xff555555ff000000,0x5577557700000000,0x7777777755445544,0xccccccccff00ff00,0xffff0000ffcc0000,0x330033ffccffcc,0x5555555566666666,0xaa00aa0088008800,0xa0aaaaa08088888,0xff888888ffaaaaaa,0x88008800aa00aa00,0xffccffccddccddcc,0xeecceecceeeeeeee,0x2222222233332222,0xffa00000ffa00000,0x5f5f555500000000,0x33003333003300,0xffee0000ffee0000,0xeeeeffff00000000,0xff11ff11ff00ff00,0x55aa55aa55aa55aa,0xbb33bb33aa00aa00,0x33223322,0x55ffff00000000,0xffffffff00550000,0xffff0000ffaa0000,0xaaffff00000000,0xffffffffddccddcc,0x3333333311001100,0x7733773355005500,0xeeeecccc,0xbbbb3333aaaa0000,0xddddccccddddcccc,0xffffffffddddcccc,0xffffffffff55ff00,0xaa00ff00000000,0xff00ff00550000,0xeeeeffffcccccccc,0xffaaffffff00ff00,0xee00ee00cc00cc00,0xff55ff00ffffff00,0xbbaabbaa33003300,0xff00ff00aa00aa00,0xff00ff00aaaaaaaa,0xcccc0000eeee0000,0xeeeeccccffffcccc,0xffaaff00ffffff00,0xffffffff55445544,0x33ffff00000000,0xff33ff00ff00ff00,0xffccff00ffffff00,0x88888888aa88aa88,0xffccccccffffcccc,0x5555444444444444,0xff000000000000,0x22eaeaea22eaeaea,0xaaf0faf0aaf0faf0,0xeeee2a2aeeee2a2a,0x2e2eaaaa2e2eaaaa,0xf0aaa0aaf0aaa0aa,0xf00cf000f00cf00,0xff0f0f00ff0f0f0,0x33003f0033003f00,0x5a5a5a5a5a5a5a5a,0xfa000000fa000000,0xaf000000af000000,0x3fff00003fff0000,0xc0ff0000c0ff0000,0xc000cc00c000cc00,0xccc00000ccc0000,0xf0003000f0003000,0xf0003000f000300,0xf3330000f3330000,0x3f3300003f330000,0xf3003300f3003300,0xc0cc00ccc0cc00cc,0x3f0033003f003300,0xf0fcfcfcf0fcfcfc,0x50f050f050f050f0,0xc000c000c000c00,0x5000500050005000,0xcf00cf00cf00cf00,0xff33ff22ff33ff22,0xcc00dd00cc00dd00,0xaaffaaaaaaffaaaa,0xeeaaeeaaeeaaeeaa,0x8f808f808f808f8,0xc8f8c8f8c8f8c8f8,0x88f8f8f888f8f8f8,0xf8f8f888f8f8f888,0xf8f888f8f8f888f8,0xf888f8f8f888f8f8,0xc4f4c4f4c4f4c4f4,0xf4444444f4444444,0x44f4f4f444f4f4f4,0xf4f4f444f4f4f444,0xf4f444f4f4f444f4,0xf444f4f4f444f4f4,0xfbc8fbc8fbc8fbc8,0xf8c8f8c8f8c8f8c8,0xfac8c8c8fac8c8c8,0xc8c8c8fac8c8c8fa,0xc8c8fac8c8c8fac8,0xc8fac8c8c8fac8c8,0xa0a3b0a0a0a3b0a,0xf4c4f4c4f4c4f4c4,0xf5c4c4c4f5c4c4c4,0x3b3b3b0a3b3b3b0a,0xc4c4f5c4c4c4f5c4,0xc4f5c4c4c4f5c4c4,0x7744774477447744,0xbb88bb88bb88bb88,0xbbbb8888bbbb8888,0x88f888f888f888f8,0x44f444f444f444f4,0xfac8fac8fac8fac8,0xafa0afa0afa0afa,0xfa0afa0afa0afa0a,0xfafa0a0afafa0a0a,0xf5c4f5c4f5c4f5c4,0xc0c0ffc0c0c0ffc0,0xff000300ff000300,0xff0c0000ff0c0000,0xff0c0000ff0c,0xfffff300fffff300,0xf3000000f300,0xcff00000cff0000,0xff000c00ff000c,0xfff3ff00fff3ff00,0xf3f3f300f3f3f300,0xcff0c0c0cff0c0c,0x33cc33cc33cc33cc,0xf0f0f0c0f0f0f0c0,0xc0f0f0f0c0f0f0f0,0xf0f0c0f0f0f0c0f0,0x3333cccc3333cccc,0xfafaeaeafafaeaea,0xfcccccccfccccccc,0xccccfcccccccfccc,0xff00ff00ff00ff0,0xccfcccccccfccccc,0xf0ff0f00f0ff0f0,0xfcfcfcccfcfcfccc,0xc0f0c0c0c0f0c0c0,0xffc0ffc0ffc0ffc0,0xffffc0c0ffffc0c0,0xfc00fc00fc00fc,0x3000300030003000,0x30003000300030,0x3030000030300000,0x303000003030,0xffffcc00ffffcc00,0x33ff000033ff0000,0xf0c0f0c0f0c0f0c0,0xffffffccffffffcc,0xccff0000ccff0000,0xffccff00ffccff00,0xc0c0f0f0c0c0f0f0,0xfffff000fffff000,0xf0000000f000,0xaafaaafaaafaaafa,0xaa0aaa0aaa0aaa0a,0xccfcccfcccfcccfc,0xf0000000f00000,0xffff00f0ffff00f0,0xf0000000f0,0xff00f000ff00f0,0xaaaafafaaaaafafa,0xaaaa0a0aaaaa0a0a,0xccccfcfcccccfcfc,0xff00fff0ff00fff0,0xffeefaeaffeefaea,0xbbaabaaabbaabaaa,0xfbaafaaafbaafaaa,0xf0a0a0a0f0a0a0a,0xfffcfcfcfffcfcfc,0xfffcf0f0fffcf0f0,0x3300300033003000,0xf300f000f300f000,0xfcff0000fcff0000,0x3333030033330300,0xffccfcccffccfccc,0xf0c0c0c0f0c0c0c,0xf3f0f0f0f3f0f0f0,0x3330303033303030,0xcfcccccccfcccccc,0xf0f0f000f0f0f00,0xffaaffaaffa00000,0xe4e44444e4e44444,0xe00eeffff00ee,0x2023333f5f50000,0xaaaaaaaa000a00aa,0xff223322ff000000,0x5f0affaaff00ff00,0xce00eeffff00ee,0xffceeeeeff000000,0xffffffff000affaa,0xb1a0b1a0ffa0ffa0,0xe4e44444eeeeeeee,0xeeeeeeeee4e44444,0xffffffff000e00ee,0xff0effeeff00ff00,0xe0e0000ffff0000,0xe0eeeee0000eeee,0xe0eeeee0f0feeee,0xfda0fda0ffa0ffa0,0xfdf00000fff00000,0x20222220f0f2222,0xf5a00000ffa0,0xf5a0f5a000000000,0xffa0ffa0,0xeca00000ffa00000,0xf5a0f5a0ffa0f5a0,0xffffffaaf5f50000,0xa0affaa00000000,0x55554444fdfdcccc,0x5757777700000000,0xeeeeeeeeececcccc,0xffaaffaaffa0ff00,0xffffffaaf0f50000,0xffaaffaaf5a05500,0xffff00000f0a0000,0xf0a0000ffff0000,0xf0affaaffffffaa,0xf0affaa0000ffaa,0xf0affaa0f0fffaa,0x33aa33aa00aa00aa,0xff00ff0000aa00aa,0xf0a00000f0f00000,0xfffaaaaafff00000,0xffaaffaa5f005500,0xff22ff2255005500,0xffccffcc00ee00ee,0xceceeeeeeeeeeeee,0xc4c44444e4e44444,0x55aa55aa77887788,0xfff5ff55ccc4cc44,0xf5f55555cccccccc,0x6666000055550000,0x7788778855aa55aa,0xff02ff22ff00ff00,0xffceffeeff00ff00,0xceceeeeeffffeeee,0xceceeeee0000eeee,0xfdfdddddfd00dd00,0xaffaa000affaa,0xffceffeecccccccc,0xff0affaaffffffaa,0xff0affaa0000ffaa,0xccccccccccceccee,0xfffdffddcccccccc,0xa00aaffff00aa,0xff0a0000ff000000,0xff0aaaaaff000000,0xffccffccffceffee,0xfff55555ff000000,0xfdfdddddfdccddcc,0xceceeeeecccceeee,0xc4c44444f5f54444,0xf5f55555f5f00000,0xceceeeeecfcfeeee,0xff0affaaff0fffaa,0xf4f44444f5f54444,0x22ee22ee00ee00ee,0xe0f0e0f000f000f0,0xf0fffff0e0eeeee,0xff0effeeff0effee,0xe0eeeee00000000,0xffffffff0e0eeeee,0xe0eeeee,0xf1f1111100000000,0xeeeeeeeeee000000,0xeeeeee0000eeee,0xeeee444444444444,0xfdf0fdf0fff0fff0,0x20f020f000f000f0,0xececffffa0a0a0a0,0xfffdffccfffdffcc,0xfd00cc00fd00cc,0xceceffff0a0a0a0a,0x44cc44cc44ee44ee,0x5500550055aa55aa,0xcc88ffaaffaaffaa,0xffaaffaacc88ffaa,0x11000033330000,0xf0fffff0f0affaa,0xccddccccffffcccc,0xffaacc88cc88cc88,0xcc88cc88ffaacc88,0xf0fffff000a00aa,0xf0f00000fff50000,0x55aa55aaffaaffaa,0xcc44cc44ee44ee44,0xeeeeccccee00cc00,0x5f5fffff0a0a0000,0xf5f5ffffa0a00000,0xccccccccffeeffcc,0xcc00cc00ee00cc,0x4444cccc4444eeee,0xff110000ff330000,0x3322000033000000,0xcc88ffaacc00ff00,0xffaaffaacc00cc00,0xa0a0a0a0aaa0aaa0,0x5555ffffaaaaaaaa,0x55550000aaaa0000,0xaaaa000055550000,0x1111111122222222,0x5555555522222222,0x303333302022222,0xcccccccc4444eeee,0xccccccccee00ee00,0xcccccccc0000eeee,0xff00ff0055aa55aa,0xfdfdddddfcfccccc,0x3131111130300000,0xf5005500f00000,0x5566556655665566,0x55445544ffff5544,0x2002200020022,0xaaaaaaaaaa880000,0x7777555577005500,0x8800aaaaaaaaaa,0xaaaaaaaa008800aa,0xff88ffaaffaaffaa,0xffaaffaaff88ffaa,0xffaaaaaaff888888,0xaaaaaa00888888,0xffffffffceceeeee,0x2022222,0xaaaaaaaaaa888888,0xaaaaaaaa00880088,0xff00ff33cc33cc,0xb0b0bbbba0a0aaaa,0xe0e00000f0f00000,0xe0e00000f0f0000,0x1f1f11110f0f0000,0x88888800aaaaaa,0xdd005500ff005500,0x202222200000000,0x3b3bbbbb0a0aaaaa,0x80888880a0aaaaa,0x3131111100000000,0xaa222222aa000000,0xaa888888aaaaaaaa,0x8888888800aa00aa,0xceceeeee,0xffffffff02022222,0xffffffffff0affaa,0xf5005500000000,0xaaa0aa00aaa0aa00,0xfff50000fff50000,0xa00aa00000000,0xa00aa,0xf5005500ff00ff00,0xff00ff000a00aa,0xa0aaaaa0a00aa00,0xaffaaff0a0aaaaa,0xa00aa000a0aaaaa,0xa0faaff0a0aaaaa,0xccccccccffeeeeee,0x8888888888aaaaaa,0x88aaaaaa88888888,0xaa00aaaa00aa00,0x55005555005500,0x5555555555aa55aa,0xaaaa8888aa888888,0xa0a00000f0a00000,0xeeee0000ffee0000,0xaa55aa55aaaaaaaa,0xcceeeeeecccceeee,0xaa888888aaaa8888,0xffaaff88ff88ff88,0xffffffff00ee00ee,0xee00ee,0xff11ff1100000000,0xeeee000000000000,0xffeeff00ffeeff00,0xffffffffeeee0000,0x1111ffff00000000,0xff11ff00ff11ff00,0xff00ff00ee00ee,0xffff000011110000,0xff00ff00ffeeffee,0xee00ee00eeeeeeee,0xff22ff22,0xffffffff00220022,0x220022,0xffddffdd00000000,0xff22ff00ff22ff00,0xffffffff22220000,0xddddffff00000000,0xffddff00ffddff00,0xffffffffdddd0000,0x2222ffff00000000,0xff00ff00220022,0xffff0000dddd0000,0xff00ff00ff22ff22,0xffddffddff00ff00,0x22220000ffff0000,0x22222200222222,0x22002222222222,0x2200220022222222,0x5f5f5f5f0a0a0a0a,0xf5f5f5f5a0a0a0a0,0xeecceecc00000000,0xffffffffeecceecc,0xeecceecc,0x1133113300000000,0x3333333322002200,0xddffddffcccccccc,0xff55ff55aa00aa00,0x55ff55ff44cc44cc,0xffffffffcceeccee,0xcceeccee,0x3311331100000000,0xcceecccccceecccc,0xffffffff00aa0000,0xff55ffff00000000,0xffddccccffddcccc,0x3333333300220022,0xf0f0f0f000a000a0,0xf0f0f0f000a000a,0xffddffddcccccccc,0xffff00aa00aa00aa,0xeeffeeffcccccccc,0xaaffaaff88cc88cc,0xaaffaaffaa00aa00,0xffeeffccffeeffcc,0xffffffffeeeecccc,0x1111333300000000,0x3322330033223300,0xf0a0f000f0a0f000,0xf0a0f000f0a0f00,0xffaaff0000000000,0xffffffffffaaff00,0x5500ff00000000,0x3333333322220000,0xf0f0f0f0a0a00000,0xf0f0f0f0a0a0000,0xff00ff00aa0000,0xff00ff00ffaaff00,0xddddffffcccccccc,0xf5f5fffff0f0f0f0,0xa0a00000f0f0f0f0,0xff55ffffff00ff00,0x5555ffff4444cccc,0x5555ffff5500ff00,0xaaff00ffaaaa0000,0xffddffccffddffcc,0x3311330033113300,0xff55ff0000000000,0xff55ff00,0xff55ff00ff00ff00,0xff00ff00ff55ff00,0xaa88ffccaa88ffcc,0xaaaaffff8888cccc,0xaaaaffffaa00ff00,0x55ff00ff55550000,0xaa88aa8800000000,0x88aa88aa00000000,0xffccffccaa88aa88,0x33003300220022,0xccffccff88aa88aa,0xf0f00005f5f0000,0xffffff00aaaaaa,0xff00ffaaaaaaaa,0xccffccffcceeccee,0xffffcccceeeecccc,0xffffff00ffaaff00,0x3300330011001100,0x3333000011110000,0x3300330033223322,0xffffccccddddcccc,0xffffff00ff55ff00,0xaa88aa88,0x33003300bbaabbaa,0x88aa88aa,0xff000000ffaaaaaa,0xffddffddffccffcc,0x5f5f00000f0f0000,0x3311331133003300,0x7755775533003300,0xffffffffaa88aa88,0x22aaaa0022aaaa,0xaa88aaaaaa88aaaa,0xffffffff00330000,0xffccffff00000000,0x220022aaaaaaaa,0xaaaaaaaa00220022,0xffffffccffccffcc,0xffccffccffcc,0xbbaabbaa00000000,0xbbaabbaa,0xffffffff88aa88aa,0x7755775500000000,0xaaaaaaaa22002200,0x22002200aaaaaaaa,0xccffccffcc00cc00,0xbb00aa00bb00aa,0xbbbbaaaa00000000,0xbbbbaaaa,0xff88ffaaff88ffaa,0xaa22aa00aa22aa00,0xff33ff0000000000,0xaaaaaaaa22220000,0xff00ff00330000,0xff00ff00ff33ff00,0x22220000aaaaaaaa,0xffccffffff00ff00,0xaaaa000088880000,0x5555000077770000,0xffffffffffcccccc,0xffffff00cccccc,0xaaaaaaaabbaabbaa,0xaa00aa00aa22aa22,0xffffff00ffccff00,0xbbbb0000aaaa0000,0xcc000000ff0000,0xffffffffa0a0aaaa,0xffaaaaaa00000000,0xffaaaaaa,0xcceeeeeecceeeeee,0xffffffff00aaaaaa,0xff55555500000000,0xaa888888aa888888,0xffcccccc00000000,0xffcccccc,0xaa000000aaaaaaaa,0xccffffffcccccccc,0xaa00aaaaaaaaaaaa,0xccffcccccccccccc,0xaaaaaaaaaa00aaaa,0xccccccccccffcccc,0xaa88aa8888888888,0xffffccccffcccccc,0xa0a0a0a0f0a0f0a0,0xeeeeeeeeffeeffee,0x4444444455445544,0x3333222222222222,0xff00aa00aa00aa,0xff00ffaaffaaffaa,0xff00cc00cc00cc,0xaaaaaa00aa00aa00,0x3333330033003300,0xaa00aa00aaaaaa00,0x3300330033333300,0x1111000011110000,0x2200220022002200,0xdddd0000dddd0000,0x55000000550000,0x5555000000000000,0x55550000]
def g_in2:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def g_in3:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def g_in4:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def g_in5:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def g_in6:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def s0_T:Nat:=0x6666666666666666
def s0_R:List Nat:=[0,1]
def s0_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2)]
theorem s0_B:baseOK s0_T s0_R s0_E=true:=by decide+kernel
def s0_Z:List SliceD:=[]
theorem s0_Z_ok:∀ s ∈ s0_Z,SliceProp true s0_R s0_T s:=fun _ h=>by cases h
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
theorem s0_tp:TabsP true s0_R s0_T s0_t:=mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide+kernel)
def s0_PM:List Nat:=[2,4]
def s0_QM:List Nat:=[1,8]
def s0_C16:=toC16 s0_t.cuts
def s0_K16:=toC16 (s0_t.kws.map mkKwM)
theorem s0_cfg:DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16:=mkDagCfg s0_B s0_tp (by decide+kernel)
def s0_code (_:Nat):Nat×Nat:=(65536,65536)
def s0s:=Packed.states g_in2 g_bank 11
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 1 [3]
set_option maxHeartbeats 0 in
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s0h 0 0 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T:Nat:=0x6a6a6a6a6a6a6a6a
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
theorem s1_s_0:SliceProp true s1_R s1_T (0xcccccccccccccccc,3,[0,2],false):=mkSlice (w:=2) s1_B s0_B s0_L (by decide+kernel)
def s1_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2],false)]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=by
 intro s hs;simp only [s1_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s1_s_0
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[],[[]],[1,3,5,6],[0,2,4,7])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide+kernel)) (by decide+kernel)
def s1_PM:List Nat:=[2,8,32,64]
def s1_QM:List Nat:=[1,4,16,0x80]
def s1_C16:=toC16 s1_t.cuts
def s1_K16:=toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 1 1 15 4 4 16 0x1111 0xffff s1_PM s1_QM s1_C16 s1_K16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (_:Nat):Nat×Nat:=(65536,65536)
def s1s:=Packed.states g_in3 g_bank 11
def s1h:=Packed.hints s1_code
def s1_d_3:=s1s 1 [7]
set_option maxHeartbeats 0 in
theorem s1_l_3:LevelN true s1_T 3 s1_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s1h 0 1 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T:Nat:=0x3e3e3e3e3e3e3e3e
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
theorem s2_s_0:SliceProp true s2_R s2_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s2_B s0_B s0_L (by decide+kernel)
def s2_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=by
 intro s hs;simp only [s2_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s2_s_0
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,4,5],[0,6,7])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide+kernel)) (by decide+kernel)
def s2_PM:List Nat:=[2,4,8,16,32]
def s2_QM:List Nat:=[1,64,0x80]
def s2_C16:=toC16 s2_t.cuts
def s2_K16:=toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 1 1 7 5 3 8 0x1249 0x7fff s2_PM s2_QM s2_C16 s2_K16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (_:Nat):Nat×Nat:=(65536,65536)
def s2s:=Packed.states g_in3 g_bank 11
def s2h:=Packed.hints s2_code
def s2_d_3:=s2s 1 [7]
set_option maxHeartbeats 0 in
theorem s2_l_3:LevelN true s2_T 3 s2_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s2h 0 1 [0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T:Nat:=0x6e6e6e6e6e6e6e6e
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
theorem s3_s_0:SliceProp true s3_R s3_T (0xf0f0f0f0f0f0f0f0,3,[0,1],false):=mkSlice (w:=4) s3_B s0_B s0_L (by decide+kernel)
def s3_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=by
 intro s hs;simp only [s3_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s3_s_0
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5,6],[0,4,7])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide+kernel)) (by decide+kernel)
def s3_PM:List Nat:=[2,4,8,32,64]
def s3_QM:List Nat:=[1,16,0x80]
def s3_C16:=toC16 s3_t.cuts
def s3_K16:=toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 1 1 7 5 3 8 0x1249 0x7fff s3_PM s3_QM s3_C16 s3_K16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (_:Nat):Nat×Nat:=(65536,65536)
def s3s:=Packed.states g_in3 g_bank 11
def s3h:=Packed.hints s3_code
def s3_d_3:=s3s 1 [7]
set_option maxHeartbeats 0 in
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s3h 0 1 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T:Nat:=0x3cec3cec3cec3cec
def s4_R:List Nat:=[0,1,2,3]
def s4_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
theorem s4_s_0:SliceProp true s4_R s4_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s4_B s1_B s1_L (by decide+kernel)
theorem s4_s_1:SliceProp true s4_R s4_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s4_B s2_B s2_L (by decide+kernel)
theorem s4_s_2:SliceProp true s4_R s4_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s4_B s3_B s3_L (by decide+kernel)
theorem s4_s_3:SliceProp true s4_R s4_T (0x5500550055005500,3,[1,2],false):=mkSlice (w:=8) s4_B s0_B s0_L (by decide+kernel)
def s4_Z:List SliceD:=[(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x5500550055005500,3,[1,2],false)]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=by
 intro s hs;simp only [s4_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s4_s_0
 · exact s4_s_1
 · exact s4_s_2
 · exact s4_s_3
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide+kernel)) (by decide+kernel)
def s4_PM:List Nat:=[4,8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def s4_QM:List Nat:=[1,2,16,0x100,0x200,0x4000,0x8000]
def s4_C16:=toC16 s4_t.cuts
def s4_K16:=toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 4 4 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s4_PM s4_QM s4_C16 s4_K16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (_:Nat):Nat×Nat:=(65536,65536)
def s4s:=Packed.states g_in4 g_bank 11
def s4h:=Packed.hints s4_code
def s4_d_5:=s4s 1 [15]
set_option maxHeartbeats 0 in
theorem s4_l_5:LevelN true s4_T 5 s4_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s4h 0 4 [0]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T:Nat:=0x2828282828282828
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
theorem s5_s_0:SliceProp true s5_R s5_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s5_B s0_B s0_L (by decide+kernel)
def s5_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=by
 intro s hs;simp only [s5_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s5_s_0
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[],[[]],[3,5],[0,1,2,4,6,7])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide+kernel)) (by decide+kernel)
def s5_PM:List Nat:=[8,32]
def s5_QM:List Nat:=[1,2,4,16,64,0x80]
def s5_C16:=toC16 s5_t.cuts
def s5_K16:=toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 1 1 63 2 6 64 65 0xfff s5_PM s5_QM s5_C16 s5_K16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (_:Nat):Nat×Nat:=(65536,65536)
def s5s:=Packed.states g_in3 g_bank 11
def s5h:=Packed.hints s5_code
def s5_d_3:=s5s 1 [7]
set_option maxHeartbeats 0 in
theorem s5_l_3:LevelN true s5_T 3 s5_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s5h 0 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T:Nat:=0x2e2e2e2e2e2e2e2e
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
def s6_Z:List SliceD:=[]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=fun _ h=>by cases h
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5],[0,4,6,7])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide+kernel)
def s6_PM:List Nat:=[2,4,8,32]
def s6_QM:List Nat:=[1,16,64,0x80]
def s6_C16:=toC16 s6_t.cuts
def s6_K16:=toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 0x1111 0xffff s6_PM s6_QM s6_C16 s6_K16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (_:Nat):Nat×Nat:=(65536,65536)
def s6s:=Packed.states g_in3 g_bank 11
def s6h:=Packed.hints s6_code
def s6_d_2:=s6s 1 [7]
set_option maxHeartbeats 0 in
theorem s6_l_2:LevelN true s6_T 2 s6_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s6h 0 0 [0]) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T:Nat:=0x2eea2eea2eea2eea
def s7_R:List Nat:=[0,1,2,3]
def s7_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s7_B s2_B s2_L (by decide+kernel)
theorem s7_s_1:SliceProp true s7_R s7_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s7_B s5_B s5_L (by decide+kernel)
theorem s7_s_2:SliceProp true s7_R s7_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s7_B s6_B s6_L (by decide+kernel)
theorem s7_s_3:SliceProp true s7_R s7_T (0xff00ff00ff00ff00,3,[0,1,2],false):=mkSlice (w:=8) s7_B s6_B s6_L (by decide+kernel)
def s7_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s7_s_0
 · exact s7_s_1
 · exact s7_s_2
 · exact s7_s_3
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[2,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def s7_QM:List Nat:=[1,4,16,0x100,0x1000,0x4000,0x8000]
def s7_C16:=toC16 s7_t.cuts
def s7_K16:=toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 4 4 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s7_PM s7_QM s7_C16 s7_K16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (_:Nat):Nat×Nat:=(65537,65537)
def s7s:=Packed.states g_in4 g_bank 11
def s7h:=Packed.hints s7_code
def s7_d_4:=s7s 1 [0x5c1f]
set_option maxHeartbeats 0 in
theorem s7_l_4:LevelN true s7_T 4 s7_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s7h 0 4 [0]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide+kernel)
def s7_x_4:=toC16 s7_d_4
set_option maxHeartbeats 0 in
theorem s7_n_4:1=s7_d_4.length:=rfl
def s7_d_5:=s7s 1 [15]
set_option maxHeartbeats 0 in
theorem s7_l_5:LevelN true s7_T 5 s7_d_5:=levelStep_fast (nl:=1) (nx:=s7_x_4) (s7h 1 4 [0]) s7_cfg s7_l_4 s7_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T:Nat:=0x2ee02ee02ee02ee0
def s8_R:List Nat:=[0,1,2,3]
def s8_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
theorem s8_s_0:SliceProp true s8_R s8_T (0x8888888888888888,3,[2,3],false):=mkSlice (w:=3) s8_B s0_B s0_L (by decide+kernel)
theorem s8_s_1:SliceProp true s8_R s8_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s8_B s6_B s6_L (by decide+kernel)
theorem s8_s_2:SliceProp true s8_R s8_T (0xff00ff00ff00ff00,3,[0,1,2],false):=mkSlice (w:=8) s8_B s6_B s6_L (by decide+kernel)
def s8_Z:List SliceD:=[(0x8888888888888888,3,[2,3],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=by
 intro s hs;simp only [s8_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s8_s_0
 · exact s8_s_1
 · exact s8_s_2
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[],[[]],[5,6,7,9,10,11,13],[0,1,2,3,4,8,12,14,15])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide+kernel)) (by decide+kernel)
def s8_PM:List Nat:=[32,64,0x80,0x200,0x400,0x800,0x2000]
def s8_QM:List Nat:=[1,2,4,8,16,0x100,0x1000,0x4000,0x8000]
def s8_C16:=toC16 s8_t.cuts
def s8_K16:=toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 3 3 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s8_PM s8_QM s8_C16 s8_K16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (_:Nat):Nat×Nat:=(65537,65537)
def s8s:=Packed.states g_in4 g_bank 11
def s8h:=Packed.hints s8_code
def s8_d_4:=s8s 1 [0x5c1f]
set_option maxHeartbeats 0 in
theorem s8_l_4:LevelN true s8_T 4 s8_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s8h 0 3 [0]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide+kernel)
def s8_x_4:=toC16 s8_d_4
set_option maxHeartbeats 0 in
theorem s8_n_4:1=s8_d_4.length:=rfl
def s8_d_5:=s8s 1 [15]
set_option maxHeartbeats 0 in
theorem s8_l_5:LevelN true s8_T 5 s8_d_5:=levelStep_fast (nl:=1) (nx:=s8_x_4) (s8h 1 3 [0]) s8_cfg s8_l_4 s8_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T:Nat:=0x2ee0eae02ee0eae0
def s9_R:List Nat:=[0,1,2,3,4]
def s9_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
theorem s9_s_0:SliceProp true s9_R s9_T (0x8888000088880000,3,[2,3],false):=mkSlice (w:=19) s9_B s0_B s0_L (by decide+kernel)
theorem s9_s_1:SliceProp true s9_R s9_T (0x4400440044004400,3,[2,4],false):=mkSlice (w:=10) s9_B s0_B s0_L (by decide+kernel)
theorem s9_s_2:SliceProp true s9_R s9_T (0xcc00cc00cc00cc00,4,[0,2,4],false):=mkSlice (w:=10) s9_B s2_B s2_L (by decide+kernel)
theorem s9_s_3:SliceProp true s9_R s9_T (0xf000f000f000f000,3,[0,1,4],false):=mkSlice (w:=12) s9_B s6_B s6_L (by decide+kernel)
theorem s9_s_4:SliceProp true s9_R s9_T (0x4444000044440000,3,[2,3],false):=mkSlice (w:=18) s9_B s0_B s0_L (by decide+kernel)
theorem s9_s_5:SliceProp true s9_R s9_T (0xf0f00000f0f00000,3,[0,1,3],false):=mkSlice (w:=20) s9_B s6_B s6_L (by decide+kernel)
theorem s9_s_6:SliceProp true s9_R s9_T (0x4444444444444444,4,[2,3,4],false):=mkSlice (w:=2) s9_B s1_B s1_L (by decide+kernel)
theorem s9_s_7:SliceProp true s9_R s9_T (0xff000000ff000000,3,[0,1,2],false):=mkSlice (w:=24) s9_B s6_B s6_L (by decide+kernel)
theorem s9_s_8:SliceProp true s9_R s9_T (0xffff0000ffff0000,6,[0,1,2,3],false):=mkSlice (w:=16) s9_B s8_B s8_L (by decide+kernel)
theorem s9_s_9:SliceProp true s9_R s9_T (0x5555000055550000,4,[1,2,3],false):=mkSlice (w:=16) s9_B s5_B s5_L (by decide+kernel)
theorem s9_s_10:SliceProp true s9_R s9_T (0xcccccccccccccccc,6,[0,2,3,4],false):=mkSlice (w:=2) s9_B s4_B s4_L (by decide+kernel)
theorem s9_s_11:SliceProp true s9_R s9_T (0xff00ff00ff00ff00,6,[0,1,2,4],false):=mkSlice (w:=8) s9_B s7_B s7_L (by decide+kernel)
def s9_Z:List SliceD:=[(0x8888000088880000,3,[2,3],false),(0x4400440044004400,3,[2,4],false),(0xcc00cc00cc00cc00,4,[0,2,4],false),(0xf000f000f000f000,3,[0,1,4],false),(0x4444000044440000,3,[2,3],false),(0xf0f00000f0f00000,3,[0,1,3],false),(0x4444444444444444,4,[2,3,4],false),(0xff000000ff000000,3,[0,1,2],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0x5555000055550000,4,[1,2,3],false),(0xcccccccccccccccc,6,[0,2,3,4],false),(0xff00ff00ff00ff00,6,[0,1,2,4],false)]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=by
 intro s hs;simp only [s9_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s9_s_0
 · exact s9_s_1
 · exact s9_s_2
 · exact s9_s_3
 · exact s9_s_4
 · exact s9_s_5
 · exact s9_s_6
 · exact s9_s_7
 · exact s9_s_8
 · exact s9_s_9
 · exact s9_s_10
 · exact s9_s_11
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(8,[(0,2,3)]),(11,[(0,2,3)])]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[],[[]],[5,6,7,9,11,13,14,15,21,22,23,25,26,27,29],[0,1,2,3,4,8,10,12,16,17,18,19,20,24,28,30,31])
set_option maxHeartbeats 0 in
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide+kernel)) (by decide+kernel)
def s9_PM:List Nat:=[32,64,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x20000000]
def s9_QM:List Nat:=[1,2,4,8,16,0x100,0x400,0x1000,0x10000,0x20000,0x40000,0x80000,0x100000,0x1000000,0x10000000,0x40000000,0x80000000]
def s9_C16:=toC16 s9_t.cuts
def s9_K16:=toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 14 14 0x1ffff 15 17 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s9_PM s9_QM s9_C16 s9_K16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (65540,9) else (65539,9)) else (bif bt v 8 then (141,9) else (137,9))) else (bif bt v 7 then (bif bt v 8 then (120,9) else (58,9)) else (bif bt v 8 then (36,9) else (32,9)))) else (bif bt v 6 then (bif bt v 7 then (149,8) else (135,8)) else (bif bt v 7 then (116,8) else (107,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (100,8) else (99,8)) else (bif bt v 7 then (92,8) else (91,8))) else (bif bt v 6 then (bif bt v 7 then (86,8) else (85,8)) else (bif bt v 7 then (78,8) else (74,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (70,8) else (68,8)) else (bif bt v 7 then (64,8) else (62,8))) else (bif bt v 6 then (bif bt v 7 then (59,8) else (57,8)) else (bif bt v 7 then (56,8) else (55,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (53,8) else (47,8)) else (bif bt v 7 then (46,8) else (44,8))) else (bif bt v 6 then (bif bt v 7 then (43,8) else (37,8)) else (bif bt v 7 then (35,8) else (33,8)))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (31,8) else (24,8)) else (bif bt v 7 then (23,8) else (22,8))) else (bif bt v 6 then (bif bt v 7 then (20,8) else (17,8)) else (65543,7))) else (bif bt v 5 then (bif bt v 6 then (98,7) else (63,7)) else (bif bt v 6 then (61,7) else (51,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (49,7) else (40,7)) else (bif bt v 6 then (38,7) else (13,7))) else (bif bt v 5 then (bif bt v 6 then (11,7) else (10,7)) else (12,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (9,6) else (8,6)) else (bif bt v 5 then (4,6) else (3,6))) else (65542,4)) else (bif bt v 3 then (7,4) else (5,4)))) else (bif bt v 1 then (bif bt v 2 then (65544,3) else (65541,3)) else (bif bt v 2 then (65537,3) else (65536,3))))
def s9s:=Packed.states g_in5 g_bank 11
def s9h:=Packed.hints s9_code
def s9_d_3:=s9s 11 [0x4e4bba4c0e3e425e64,0xbfe017534071f2786,0xbe01753405be00b334,0xbabc310bfe00b33405,0xd5e1888d793c320bf8,0x1c4a199302dc5]
set_option maxHeartbeats 0 in
theorem s9_l_3:LevelN true s9_T 3 s9_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s9h 0 14 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide+kernel)
def s9_x_3:=toC16 s9_d_3
set_option maxHeartbeats 0 in
theorem s9_n_3:11=s9_d_3.length:=rfl
abbrev s9L4:=LevelN true s9_T 4
theorem s9g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s9_T 3 14 14 11 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s9_PM s9_QM s9_C16 s9_K16 s9_t.perms s9_x_3 Wp hs=true):s9L4 Wp:=levelStep_fast (nl:=11) (nx:=s9_x_3) hs s9_cfg s9_l_3 s9_n_3 rfl h
def s9d4_0:=s9s 40 [0x86a15266187161ee63,0x2a4ca18a1ee1526318,0x87b4d83177c8e30644,0x9b038c4244bce81c76,0x607189799838ed097,0xe81c7c8981c7cb01b,0x6cb81c768d81c6212f,0x1b06071bc33071da78,0x4bccabc380983038f9,0x4bcc625e16653e580,0xfcd8304bc2ccc618a3,0x4fc9630afc8e16f804,0xffcb01b061c691c314,0x9237e580d2323c89a2,0xcb9cb03c32f2c02ea6,0x7c06c0416f80d9810d,0x599a4316d60348c0b,0xf2c06cb5810dcd96b0,0xe6d1310e6d603605b,0x2d0c8935]
set_option maxHeartbeats 0 in
theorem s9l4_0:s9L4 s9d4_0:=s9g4 (s9h 11 14 [0x2028296e12ffeffc]) (by decide+kernel)
def s9d4_1:=s9s 40 [0xed601753491bdac069,0xa460bfe03606290592,0x53e5802ccd218bcb01,0x43a64de42b24717578,0xfe4164e17fe41fe6ce,0x2ffc9e1985fc5d49c2,0x4de4f03fcca583c89a,0xe4164be457e47e4586,0xe461e4d237e4f0c646,0x32f2175786343be447,0x388d4425e1d390d9bc,0xe4e0b71b32e07b85b9,0xb24e1816ef0cc41a16,0x1619342dc2cc9c16e2,0x996d187936d21e936d,0x7bcd8583689b69e07f,0xb2709faf19382dc4fc,0x3fcd816e57e4e0b720,0x16fc8]
set_option maxHeartbeats 0 in
theorem s9l4_1:s9L4 s9d4_1:=s9g4 (s9h 8 19 [0x88ee3fe2dede]) (by decide+kernel)
def s9d4_2:=s9s 26 [0xe0b7e4f0cc16e2ea4e,0x616f686ccd816e71e4,0xd9685d5e18c8dc4fc9,0x6235b43666c235b4f0,0xc318c5e5238c235786,0xf0c6305fde198621fb,0xff23862f27863182ea,0x5104b87123225c1590,0xf717f270c8a1993464,0xd79c3fc8e2fe1664e0,0x6c0f75e92586296192,0x183228826c18712322,0x18322bd665]
set_option maxHeartbeats 0 in
theorem s9l4_2:s9L4 s9d4_2:=s9g4 (s9h 9 19 [0xc7b7b3b3b7fddc]) (by decide+kernel)
def s9_d_4:=(s9d4_0 ++ (s9d4_1 ++ s9d4_2))
theorem s9_l_4:s9L4 s9_d_4:=(LevelN_append s9l4_0 (LevelN_append s9l4_1 s9l4_2))
def s9_x_4:=toC16 s9_d_4
set_option maxHeartbeats 0 in
theorem s9_n_4:106=s9_d_4.length:=by decide+kernel
abbrev s9L5:=LevelN true s9_T 5
theorem s9g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s9_T 4 14 14 106 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s9_PM s9_QM s9_C16 s9_K16 s9_t.perms s9_x_4 Wp hs=true):s9L5 Wp:=levelStep_fast (nl:=106) (nx:=s9_x_4) hs s9_cfg s9_l_4 s9_n_4 rfl h
def s9d5_0:=s9s 40 [0x17bc9e3110c8ebda3e,0xccc30e448f70e44ae3,0x4f1841ef0ce302a483,0x815266187164718be2,0x5267181ee1526708f1,0x6718152166670c5181,0x9e1ee15e4f18152302,0x49e302bde19c8342bc,0x973e05785993c2bc56,0x5e5e0e31ed2f071e00,0x80d81c621380f81c62,0x92e0c0e3c06e0e3b5,0xb81c65e0e3b44c0e31,0x2e7c181c64e0e3785e,0xf2bdac06226cc06221,0xed2f5ac03da6d1ed12,0xe15d7cc7e4163f4451,0x979b442700979d47b5,0x16b00]
set_option maxHeartbeats 0 in
theorem s9l5_0:s9L5 s9d5_0:=s9g5 (s9h 36 14 [0x36f6f660ac18a930d9,0x112159ef5d9ddd9245,0xfba536ed414f78]) (by decide+kernel)
def s9d5_1:=s9s 40 [0xea3f4471f8cc025e67,0xc8e304bcaf704bcaeb,0x9f9b44fc8449e304b,0x93c4fce13cafc7f6b0,0xe347f6b01089b4609f,0x174610893c110893c,0xe084e07875e5809bcb,0x70da0ad603685be02,0xb7b580d832d6036dac,0xd6027d36dac07266c0,0x6dc072a4db5cb01b6,0x607867b581e1b6e5ac,0x93f005996c317016c6,0x9cb01b4622393c6105,0x6600b3358628cc06b1,0x1f1279cc8fce5f0134,12]
set_option maxHeartbeats 0 in
theorem s9l5_1:s9L5 s9d5_1:=s9g5 (s9h 63 22 [0xcfe7f0e0110071ffdc,0x148fb9660138d4e9a3,0x2d10e4f8f31c02a00,0x8700c033cd3805a29c,0x19000d00b00c843f3,0x747c798f85c03613ce,0xf2af29cbcfc03003f6,0x1d700882fc1e5f5d7]) (by decide+kernel)
def s9d5_2:=s9s 40 [0xcd630e649e12e1665b,0xc9e15c5d47e3025c2c,0xbff22772384f05c89f,0x227f220b27f20ff268,0xf217527f24492791bf,0x95c4246cde1d793c23,0x123a65d5f71f8848ac,0xc9c16ef0bd702dcbc2,0x1ef689e302dc9c082d,0xd9974e3c7f6884c9e,0x19c836d13ed0c093ed,0x42b24fb43de4d1969e,0x7da1d326da1d3386db,0x2da27da0ff2691cda2,0xe0b713f275a0b32786,0x5c0b7b46e0b7e44]
set_option maxHeartbeats 0 in
theorem s9l5_2:s9L5 s9d5_2:=s9g5 (s9h 71 60 [0x29ade2b930d2cd8141,0x13bd2c81654ccccf28,0xe47a45d8de58a98e29,0xaa2a1651968f2523e9,0xaaa79d9d1c5493796,0xbe2c585f21f65]) (by decide+kernel)
def s9d5_3:=s9s 40 [0xd13f27d2785bda786e,0x4fb44164fb427e3de6,0x64fa6de427e4fb457e,0x43bb44fb48924fb43a,0x27dae41fe6de44fa4f,0xb93c33da1752791bda,0x27dcb4f0cf697e49f6,0xd9936d0d9bc36da38f,0x155fd2790aafd93ed0,0xe3fb888a5e21578472,0x5bc33a1e8fcb0c7ebf,0x6cde19c8d5e178622,0xf1fb008fc8d46ccbc3,0x91d8c7867781fe5730,0xe11e31e19c607bbc33,0x99c672786718626f0c,0xf03fc8e31e07f]
set_option maxHeartbeats 0 in
theorem s9l5_3:s9L5 s9d5_3:=s9g5 (s9h 60 96 [0xdb3dfdebf517c2b496,0x29e758bad5079b87e7,0x861609a4f6fc48a0ba,0xa779854f22b21c8a2,0xf31bec3667d678a34a,0x779778e]) (by decide+kernel)
def s9d5_4:=s9s 40 [0xc63c0b3338628c7863,0xf793d80c7e31e05998,0x3278c15923b028fc60,0x8628225820ff27821d,0x74c9e3a627e4f6071f,0x7e703fc9e308e48e30,0x9a3f1911e8c88fcb04,0x3c621a93c23c3dc9e8,0xb32787b98993c621f9,0x17f270c17fe46e3130,0x2787bf2278c175278c,0x218127f20b327862f2,0x4f0f70ff278c2c127f,0xf93d8243fc9e3021fe,0x7159338c2c32796087,0x83224f0c50f7258c0f,1]
set_option maxHeartbeats 0 in
theorem s9l5_4:s9L5 s9d5_4:=s9g5 (s9h 64 107 [0x1470433258939349cc,0x28668cc3ce5164dc4d,0xb1453a8595d5baf470,0x50bae0a47d9b759796,0xd4662d592b95548ae5,0x259c1052f8]) (by decide+kernel)
def s9d5_5:=s9s 3 [0x1e4f1889a4f183224d,0x186]
set_option maxHeartbeats 0 in
theorem s9l5_5:s9L5 s9d5_5:=s9g5 (s9h 7 117 [0x5cb3259ade]) (by decide+kernel)
def s9_d_5:=((s9d5_0 ++ (s9d5_1 ++ s9d5_2)) ++ (s9d5_3 ++ (s9d5_4 ++ s9d5_5)))
theorem s9_l_5:s9L5 s9_d_5:=(LevelN_append (LevelN_append s9l5_0 (LevelN_append s9l5_1 s9l5_2)) (LevelN_append s9l5_3 (LevelN_append s9l5_4 s9l5_5)))
def s9_x_5:=toC16 s9_d_5
set_option maxHeartbeats 0 in
theorem s9_n_5:203=s9_d_5.length:=by decide+kernel
abbrev s9L6:=LevelN true s9_T 6
theorem s9g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s9_T 5 14 14 203 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s9_PM s9_QM s9_C16 s9_K16 s9_t.perms s9_x_5 Wp hs=true):s9L6 Wp:=levelStep_fast (nl:=203) (nx:=s9_x_5) hs s9_cfg s9_l_5 s9_n_5 rfl h
def s9d6_0:=s9s 40 [0x285eb413e4dc013e5d,0x2171e8cf84f4431ffc,0xbc7223f20f3c5e702f,0xde17ee10797c2a483c,0xb1f9c58fc610793c83,0x5fb815e5f181524760,0x815e4f0415e4f0af78,0xc44bc1c63e0e3c05e1,0x697f004b974c447d80,0x1fe012f2f8f68ff00f,0x4be27e3fc027e5f12f,0x7442701748447f8084,0x2fdcc05fb5809b6b01,0xc070be0b017f03c]
set_option maxHeartbeats 0 in
theorem s9l6_0:s9L6 s9d6_0:=s9g6 (s9h 123 14 [0x91a9316e6256fa2a66,0xbd9ecd8d3a776cf76c,0xb36d81e6250d7b095b,0x3cd4f35a27071f613d,0x94e636e1b66d4f353c,0x53aa8173282f115b8,0x959a3cc69d4b365b31,0x566f791f2f9d9e4bc7,0x20b6c05685a8514aea,0xf57ed21]) (by decide+kernel)
def s9d6_1:=s9s 40 [0xf82413c660278cc05f,0x23f27d1f8ad8fd8347,0x9e3025c9e3025cbe3e,0x2f0afc85fc87e12f20,0x7c21270be08424be21,0xe17ee5a2f9c98f82dc,0x5a27da384f05689f69,0x93ed1c99382ded1386,0xf6b913ed13e93ed09f,0x2fb4f09f72d13ce545,0xef08649f708649e42a,0xb147f707b4bf7183cb,0x3dc7f703dcbf71e15c,0x1098fc]
set_option maxHeartbeats 0 in
theorem s9l6_1:s9L6 s9d6_1:=s9g6 (s9h 193 49 [0x4b0022877b75f8bcc,0xae273f1e9a780a80,0x400591ee02c0d700d8,0x2e8af1af12f014c00b,0x17c480bc005d15f20,0xb011400c20de720300,0x6700330019477b7e,0x163fee035001a400d0,0x78f3011c0feb160360,0x903bc06f0037001b43,0xe600720038801c000,0xec007513e1f301c00,0x7580e200791bf01dc0,0x9003d816f01c800f40,0x1f800fa1580f827c04,0xc07301fdeac07f1bf0,0x4089f0200480962d,0x840041801e86fc082,0x404d00430021400980,0x3f80f600880be0418b,0x302fdb2c08b0be0450,0x23c2f811c2fe03f002,0x3f81000090004208f0,0x478022c01242fe0488,0x42801400126004f00,0xff7f7c051004a03f86,0xc37c098004b802585,0x991be02901f024c081,0x1360443026c0134240,0xf8b02740b5702702d8,0x67c09e1ccaa8668c8e,0xea03027c13346]) (by decide+kernel)
def s9d6_2:=s9s 34 [0x9bc2fa25bc2f82b85f,0xc8347e3023f1b31f8d,0x427e5f18f08e31e15,0xc5647e083dcbe3de3f,0x1d3385f18089e08e13,0xbe30e13c8e47e3a63f,0x7e303dcbe1fe3f19c8,0x278c1812f8598fc314,0xc672278c313278478c,0xc0f72787f8bc607f93,0x1278c0b3278628c278,0x397178c18]
set_option maxHeartbeats 0 in
theorem s9l6_2:s9L6 s9d6_2:=s9g6 (s9h 195 160 [0x5ab16aea4d545e1343,0x358abd488362b54662,0x7622652b166b21cd89,0x3b56d99561f95d76dc,0x65fb0e089b31b2c156,0x9c6f356fe8abcdd49c,0x4ba4aba5564a492134,0x898a81bb598b113b59,0xe8babd586bfe677fa0,0x872614be5da5439114,0x24c3345f2e254f280d,0xf61826dd3618599763,0x576c4bc161b9f38dae,0x48ba74aa35d9d61b28,0xc36514a99e4def5105,0xd34bda9766c358b0fa,0x54bd36495d27254292,0x3aa4e27550a6e2eebf,0x178ccac45e9b]) (by decide+kernel)
def s9_d_6:=(s9d6_0 ++ (s9d6_1 ++ s9d6_2))
theorem s9_l_6:s9L6 s9_d_6:=(LevelN_append s9l6_0 (LevelN_append s9l6_1 s9l6_2))
def s9_x_6:=toC16 s9_d_6
set_option maxHeartbeats 0 in
theorem s9_n_6:114=s9_d_6.length:=by decide+kernel
def s9_d_7:=s9s 23 [0xe0fca0fc27c7e1063f,0x63f0a91f9078fcf0ff,0x8ff00fc2bc7f107e21,0x2fb42fb43f1091f84b,0x7e087ef07f707e432,0x1205e305e307e7]
set_option maxHeartbeats 0 in
theorem s9_l_7:LevelN true s9_T 7 s9_d_7:=levelStep_fast (nl:=114) (nx:=s9_x_6) (s9h 182 14 [0xb76c2a6f5d88f029ee,0xd4e6db17547b6decbb,0xc26d347066369a3db6,0x5b7d7279b33bb95d9c,0xe73d4cebe54736ce96,0xa758ce3950def646ee,0x6eb2be3536389ee892,0x8545fdca5c4b3128cc,0x45576dd2b3c829b5c6,0x6af87949a4566b049e,0xf9ed44ecd7b5fd80b1,0x6f25b950777d8883dd,0xc87fbf1eb9abe26593,0xbac3717c76975b5c6a,0x2b97c71d74caed9]) s9_cfg s9_l_6 s9_n_6 rfl (by decide+kernel)
def s9_x_7:=toC16 s9_d_7
set_option maxHeartbeats 0 in
theorem s9_n_7:23=s9_d_7.length:=rfl
def s9_d_8:=s9s 1 [31]
set_option maxHeartbeats 0 in
theorem s9_l_8:LevelN true s9_T 8 s9_d_8:=levelStep_fast (nl:=23) (nx:=s9_x_7) (s9h 15 14 [0xdb6db3bb1ed91c]) s9_cfg s9_l_7 s9_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 9 := lowSearch s9_B s9_l_8 (by decide +kernel)

def s10_T:Nat:=0x1a1a1a1a1a1a1a1a
def s10_R:List Nat:=[0,1,2]
def s10_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0x3333333333333333,3,[0,2],false):=mkSlice (w:=0) s10_B s0_B s0_L (by decide+kernel)
def s10_Z:List SliceD:=[(0x3333333333333333,3,[0,2],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s10_s_0
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4],[0,2,5,6,7])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[2,8,16]
def s10_QM:List Nat:=[1,4,32,64,0x80]
def s10_C16:=toC16 s10_t.cuts
def s10_K16:=toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 1 1 31 3 5 32 0x421 0x7fff s10_PM s10_QM s10_C16 s10_K16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (_:Nat):Nat×Nat:=(65536,65536)
def s10s:=Packed.states g_in3 g_bank 11
def s10h:=Packed.hints s10_code
def s10_d_3:=s10s 1 [7]
set_option maxHeartbeats 0 in
theorem s10_l_3:LevelN true s10_T 3 s10_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s10h 0 1 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T:Nat:=0x2c2c2c2c2c2c2c2c
def s11_R:List Nat:=[0,1,2]
def s11_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s11_B s0_B s0_L (by decide+kernel)
def s11_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s11_s_0
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[],[[]],[2,3,5],[0,1,4,6,7])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[4,8,32]
def s11_QM:List Nat:=[1,2,16,64,0x80]
def s11_C16:=toC16 s11_t.cuts
def s11_K16:=toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 1 1 31 3 5 32 0x421 0x7fff s11_PM s11_QM s11_C16 s11_K16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (_:Nat):Nat×Nat:=(65536,65536)
def s11s:=Packed.states g_in3 g_bank 11
def s11h:=Packed.hints s11_code
def s11_d_3:=s11s 1 [7]
set_option maxHeartbeats 0 in
theorem s11_l_3:LevelN true s11_T 3 s11_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s11h 0 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T:Nat:=0xacacacacacacacac
def s12_R:List Nat:=[0,1,2]
def s12_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
def s12_Z:List SliceD:=[]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=fun _ h=>by cases h
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide+kernel)
def s12_PM:List Nat:=[4,8,32,0x80]
def s12_QM:List Nat:=[1,2,16,64]
def s12_C16:=toC16 s12_t.cuts
def s12_K16:=toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 0 0 15 4 4 16 0x1111 0xffff s12_PM s12_QM s12_C16 s12_K16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (_:Nat):Nat×Nat:=(65536,65536)
def s12s:=Packed.states g_in3 g_bank 11
def s12h:=Packed.hints s12_code
def s12_d_2:=s12s 1 [7]
set_option maxHeartbeats 0 in
theorem s12_l_2:LevelN true s12_T 2 s12_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s12h 0 0 [0]) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 3 := lowSearch s12_B s12_l_2 (by decide +kernel)

def s13_T:Nat:=0x1aca1aca1aca1aca
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,4,12)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0x5050505050505050,3,[1,3],false):=mkSlice (w:=4) s13_B s0_B s0_L (by decide+kernel)
theorem s13_s_1:SliceProp true s13_R s13_T (0x3300330033003300,3,[0,2],false):=mkSlice (w:=8) s13_B s0_B s0_L (by decide+kernel)
theorem s13_s_2:SliceProp true s13_R s13_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s13_B s10_B s10_L (by decide+kernel)
theorem s13_s_3:SliceProp true s13_R s13_T (0x3333333333333333,4,[3,0,2],false):=mkSlice (w:=0) s13_B s11_B s11_L (by decide+kernel)
theorem s13_s_4:SliceProp true s13_R s13_T (0xff00ff00ff00ff,3,[1,0,2],false):=mkSlice (w:=0) s13_B s12_B s12_L (by decide+kernel)
theorem s13_s_5:SliceProp true s13_R s13_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s13_B s6_B s6_L (by decide+kernel)
def s13_Z:List SliceD:=[(0x5050505050505050,3,[1,3],false),(0x3300330033003300,3,[0,2],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0x3333333333333333,4,[3,0,2],false),(0xff00ff00ff00ff,3,[1,0,2],false),(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
 · exact s13_s_0
 · exact s13_s_1
 · exact s13_s_2
 · exact s13_s_3
 · exact s13_s_4
 · exact s13_s_5
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[],[[]],[1,3,6,7,9,11,12],[0,2,4,5,8,10,13,14,15])
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[2,8,64,0x80,0x200,0x800,0x1000]
def s13_QM:List Nat:=[1,4,16,32,0x100,0x400,0x2000,0x4000,0x8000]
def s13_C16:=toC16 s13_t.cuts
def s13_K16:=toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 6 6 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s13_PM s13_QM s13_C16 s13_K16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65544,1) else (65541,1))
def s13s:=Packed.states g_in4 g_bank 11
def s13h:=Packed.hints s13_code
def s13_d_4:=s13s 2 [0x7cdc276113152d]
set_option maxHeartbeats 0 in
theorem s13_l_4:LevelN true s13_T 4 s13_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s13h 0 6 [0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide+kernel)
def s13_x_4:=toC16 s13_d_4
set_option maxHeartbeats 0 in
theorem s13_n_4:2=s13_d_4.length:=rfl
def s13_d_5:=s13s 8 [0x4c547f00e8858fa01f,0xc717b82f707cc547]
set_option maxHeartbeats 0 in
theorem s13_l_5:LevelN true s13_T 5 s13_d_5:=levelStep_fast (nl:=2) (nx:=s13_x_4) (s13h 3 6 [0x1a0]) s13_cfg s13_l_4 s13_n_4 rfl (by decide+kernel)
def s13_x_5:=toC16 s13_d_5
set_option maxHeartbeats 0 in
theorem s13_n_5:8=s13_d_5.length:=rfl
def s13_d_6:=s13s 1 [15]
set_option maxHeartbeats 0 in
theorem s13_l_6:LevelN true s13_T 6 s13_d_6:=levelStep_fast (nl:=8) (nx:=s13_x_5) (s13h 4 6 [15]) s13_cfg s13_l_5 s13_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T:Nat:=0xab80ab80ab80ab8
def s14_R:List Nat:=[0,1,2,3]
def s14_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s14_B s0_B s0_L (by decide+kernel)
theorem s14_s_1:SliceProp true s14_R s14_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s14_B s11_B s11_L (by decide+kernel)
theorem s14_s_2:SliceProp true s14_R s14_T (0xff00ff00ff00ff,3,[0,2,1],false):=mkSlice (w:=0) s14_B s12_B s12_L (by decide+kernel)
def s14_Z:List SliceD:=[(0x2222222222222222,3,[2,3],false),(0x3333333333333333,4,[0,2,3],false),(0xff00ff00ff00ff,3,[0,2,1],false)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s14_s_0
 · exact s14_s_1
 · exact s14_s_2
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[],[[]],[3,4,5,7,9,11],[0,1,2,6,8,10,12,13,14,15])
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[8,16,32,0x80,0x200,0x800]
def s14_QM:List Nat:=[1,2,4,64,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s14_C16:=toC16 s14_t.cuts
def s14_K16:=toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 3 3 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s14_PM s14_QM s14_C16 s14_K16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s14s:=Packed.states g_in4 g_bank 11
def s14h:=Packed.hints s14_code
def s14_d_3:=s14s 2 [0xb06392961132c]
set_option maxHeartbeats 0 in
theorem s14_l_3:LevelN true s14_T 3 s14_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s14h 0 3 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide+kernel)
def s14_x_3:=toC16 s14_d_3
set_option maxHeartbeats 0 in
theorem s14_n_3:2=s14_d_3.length:=rfl
def s14_d_4:=s14s 3 [0x638f90d8f961d]
set_option maxHeartbeats 0 in
theorem s14_l_4:LevelN true s14_T 4 s14_d_4:=levelStep_fast (nl:=2) (nx:=s14_x_3) (s14h 2 3 [6]) s14_cfg s14_l_3 s14_n_3 rfl (by decide+kernel)
def s14_x_4:=toC16 s14_d_4
set_option maxHeartbeats 0 in
theorem s14_n_4:3=s14_d_4.length:=rfl
def s14_d_5:=s14s 1 [15]
set_option maxHeartbeats 0 in
theorem s14_l_5:LevelN true s14_T 5 s14_d_5:=levelStep_fast (nl:=3) (nx:=s14_x_4) (s14h 2 3 [2]) s14_cfg s14_l_4 s14_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T:Nat:=0x3ee03ee03ee03ee
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s15_B s2_B s2_L (by decide+kernel)
def s15_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s15_s_0
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[2,4,8,32,64,0x80,0x100,0x200]
def s15_QM:List Nat:=[1,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s15_C16:=toC16 s15_t.cuts
def s15_K16:=toC16 (s15_t.kws.map mkKwM)
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s15_PM s15_QM s15_C16 s15_K16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (_:Nat):Nat×Nat:=(65536,65536)
def s15s:=Packed.states g_in4 g_bank 11
def s15h:=Packed.hints s15_code
def s15_d_4:=s15s 1 [15]
set_option maxHeartbeats 0 in
theorem s15_l_4:LevelN true s15_T 4 s15_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s15h 0 1 [0]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T:Nat:=0xeee2eee2eee2eee2
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0xf0f0f0f0f0f0f0f,3,[3,0,1],false):=mkSlice (w:=0) s16_B s12_B s12_L (by decide+kernel)
def s16_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[3,0,1],false)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s16_s_0
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[2,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s16_QM:List Nat:=[1,4,8,16,0x100,0x1000]
def s16_C16:=toC16 s16_t.cuts
def s16_K16:=toC16 (s16_t.kws.map mkKwM)
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s16_PM s16_QM s16_C16 s16_K16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (_:Nat):Nat×Nat:=(65536,65536)
def s16s:=Packed.states g_in4 g_bank 11
def s16h:=Packed.hints s16_code
def s16_d_3:=s16s 1 [15]
set_option maxHeartbeats 0 in
theorem s16_l_3:LevelN true s16_T 3 s16_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s16h 0 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T:Nat:=0x88ba88ba88ba88ba
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
def s17_Z:List SliceD:=[]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=fun _ h=>by cases h
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide+kernel)
def s17_PM:List Nat:=[2,8,16,32,0x80,0x800,0x8000]
def s17_QM:List Nat:=[1,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s17_C16:=toC16 s17_t.cuts
def s17_K16:=toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s17_PM s17_QM s17_C16 s17_K16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (_:Nat):Nat×Nat:=(65536,65536)
def s17s:=Packed.states g_in4 g_bank 11
def s17h:=Packed.hints s17_code
def s17_d_3:=s17s 1 [15]
set_option maxHeartbeats 0 in
theorem s17_l_3:LevelN true s17_T 3 s17_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s17h 0 0 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T:Nat:=0xaaacaaacaaacaaac
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
theorem s18_s_0:SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false):=mkSlice (w:=0) s18_B s12_B s12_L (by decide+kernel)
def s18_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=by
 intro s hs;simp only [s18_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s18_s_0
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[],[[]],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide+kernel)) (by decide+kernel)
def s18_PM:List Nat:=[4,8,32,0x80,0x200,0x800,0x2000,0x8000]
def s18_QM:List Nat:=[1,2,16,64,0x100,0x400,0x1000,0x4000]
def s18_C16:=toC16 s18_t.cuts
def s18_K16:=toC16 (s18_t.kws.map mkKwM)
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s18_PM s18_QM s18_C16 s18_K16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (_:Nat):Nat×Nat:=(65536,65536)
def s18s:=Packed.states g_in4 g_bank 11
def s18h:=Packed.hints s18_code
def s18_d_3:=s18s 1 [15]
set_option maxHeartbeats 0 in
theorem s18_l_3:LevelN true s18_T 3 s18_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s18h 0 1 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T:Nat:=0xefe0efe0efe0efe
def s19_R:List Nat:=[0,1,2,3]
def s19_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0x5555555555555555,3,[1,2,3],false):=mkSlice (w:=0) s19_B s6_B s6_L (by decide+kernel)
def s19_Z:List SliceD:=[(0x5555555555555555,3,[1,2,3],false)]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=by
 intro s hs;simp only [s19_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s19_s_0
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x400,0x800]
def s19_QM:List Nat:=[1,0x100,0x1000,0x2000,0x4000,0x8000]
def s19_C16:=toC16 s19_t.cuts
def s19_K16:=toC16 (s19_t.kws.map mkKwM)
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s19_PM s19_QM s19_C16 s19_K16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (_:Nat):Nat×Nat:=(65536,65536)
def s19s:=Packed.states g_in4 g_bank 11
def s19h:=Packed.hints s19_code
def s19_d_3:=s19s 1 [15]
set_option maxHeartbeats 0 in
theorem s19_l_3:LevelN true s19_T 3 s19_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s19h 0 1 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T:Nat:=0x3ccfad803ccfad8
def s20_R:List Nat:=[0,1,2,3,4]
def s20_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0x505000005050000,3,[1,3],false):=mkSlice (w:=16) s20_B s0_B s0_L (by decide+kernel)
theorem s20_s_1:SliceProp true s20_R s20_T (0xaaaa0000aaaa0000,4,[1,2,3],false):=mkSlice (w:=17) s20_B s10_B s10_L (by decide+kernel)
theorem s20_s_2:SliceProp true s20_R s20_T (0x1100110011001100,3,[2,4],false):=mkSlice (w:=8) s20_B s0_B s0_L (by decide+kernel)
theorem s20_s_3:SliceProp true s20_R s20_T (0xff000000ff,3,[1,2,0],false):=mkSlice (w:=0) s20_B s12_B s12_L (by decide+kernel)
theorem s20_s_4:SliceProp true s20_R s20_T (0x3300330033003300,4,[0,2,4],false):=mkSlice (w:=8) s20_B s2_B s2_L (by decide+kernel)
theorem s20_s_5:SliceProp true s20_R s20_T (0x5500550055005500,4,[2,1,4],false):=mkSlice (w:=8) s20_B s10_B s10_L (by decide+kernel)
theorem s20_s_6:SliceProp true s20_R s20_T (0x333300003333,3,[3,2,0],false):=mkSlice (w:=0) s20_B s12_B s12_L (by decide+kernel)
theorem s20_s_7:SliceProp true s20_R s20_T (0xa0a0a0a0a0a0a0a,4,[1,3,4],false):=mkSlice (w:=1) s20_B s3_B s3_L (by decide+kernel)
theorem s20_s_8:SliceProp true s20_R s20_T (0xff00ff00ff00ff00,5,[0,2,1,4],false):=mkSlice (w:=8) s20_B s15_B s15_L (by decide+kernel)
theorem s20_s_9:SliceProp true s20_R s20_T (0x3333333333333333,6,[3,0,2,4],false):=mkSlice (w:=0) s20_B s14_B s14_L (by decide+kernel)
theorem s20_s_10:SliceProp true s20_R s20_T (0x5555555555555555,7,[2,1,4,3],false):=mkSlice (w:=0) s20_B s13_B s13_L (by decide+kernel)
theorem s20_s_11:SliceProp true s20_R s20_T (0xc0c0c0c0c0c0c0c,3,[0,4,3],false):=mkSlice (w:=2) s20_B s6_B s6_L (by decide+kernel)
theorem s20_s_12:SliceProp true s20_R s20_T (0xf0f0f0f0f0f0f0f,6,[0,4,1,3],false):=mkSlice (w:=0) s20_B s8_B s8_L (by decide+kernel)
theorem s20_s_13:SliceProp true s20_R s20_T (0xa0a0a0a0a0a0a0a0,3,[1,3,4],false):=mkSlice (w:=5) s20_B s6_B s6_L (by decide+kernel)
theorem s20_s_14:SliceProp true s20_R s20_T (0xffff0000ffff,4,[2,0,1,3],false):=mkSlice (w:=0) s20_B s16_B s16_L (by decide+kernel)
theorem s20_s_15:SliceProp true s20_R s20_T (0xf0f0f0f0f0f0f0f0,4,[4,3,0,1],true):=mkSlice (w:=4) s20_B s17_B s17_L (by decide+kernel)
theorem s20_s_16:SliceProp true s20_R s20_T (0x4444444444444444,3,[2,4,3],false):=mkSlice (w:=2) s20_B s6_B s6_L (by decide+kernel)
theorem s20_s_17:SliceProp true s20_R s20_T (0xff00ff00ff00ff,4,[1,2,0,4],false):=mkSlice (w:=0) s20_B s18_B s18_L (by decide+kernel)
theorem s20_s_18:SliceProp true s20_R s20_T (0xcccccccccccccccc,4,[0,2,4,3],false):=mkSlice (w:=2) s20_B s19_B s19_L (by decide+kernel)
theorem s20_s_19:SliceProp true s20_R s20_T (0x55005500550055,3,[1,2,4],false):=mkSlice (w:=0) s20_B s12_B s12_L (by decide+kernel)
theorem s20_s_20:SliceProp true s20_R s20_T (0xf000f000f000f00,3,[0,4,1],false):=mkSlice (w:=8) s20_B s6_B s6_L (by decide+kernel)
def s20_Z:List SliceD:=[(0x505000005050000,3,[1,3],false),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0x1100110011001100,3,[2,4],false),(0xff000000ff,3,[1,2,0],false),(0x3300330033003300,4,[0,2,4],false),(0x5500550055005500,4,[2,1,4],false),(0x333300003333,3,[3,2,0],false),(0xa0a0a0a0a0a0a0a,4,[1,3,4],false),(0xff00ff00ff00ff00,5,[0,2,1,4],false),(0x3333333333333333,6,[3,0,2,4],false),(0x5555555555555555,7,[2,1,4,3],false),(0xc0c0c0c0c0c0c0c,3,[0,4,3],false),(0xf0f0f0f0f0f0f0f,6,[0,4,1,3],false),(0xa0a0a0a0a0a0a0a0,3,[1,3,4],false),(0xffff0000ffff,4,[2,0,1,3],false),(0xf0f0f0f0f0f0f0f0,4,[4,3,0,1],true),(0x4444444444444444,3,[2,4,3],false),(0xff00ff00ff00ff,4,[1,2,0,4],false),(0xcccccccccccccccc,4,[0,2,4,3],false),(0x55005500550055,3,[1,2,4],false),(0xf000f000f000f00,3,[0,4,1],false)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s20_s_0
 · exact s20_s_1
 · exact s20_s_2
 · exact s20_s_3
 · exact s20_s_4
 · exact s20_s_5
 · exact s20_s_6
 · exact s20_s_7
 · exact s20_s_8
 · exact s20_s_9
 · exact s20_s_10
 · exact s20_s_11
 · exact s20_s_12
 · exact s20_s_13
 · exact s20_s_14
 · exact s20_s_15
 · exact s20_s_16
 · exact s20_s_17
 · exact s20_s_18
 · exact s20_s_19
 · exact s20_s_20
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[(0,2,3)]),(11,[]),(12,[]),(9,[(1,1,3)]),(13,[]),(14,[]),(10,[(1,0,1)]),(10,[(3,0,3)]),(10,[(3,1,2)]),(10,[]),(15,[]),(9,[(1,2,3)]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(10,[(0,2,3),(1,4,1)]),(9,[(1,1,3),(0,4,0)])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[],[[]],[3,4,6,7,9,11,12,13,14,15,18,19,22,23,24,25],[0,1,2,5,8,10,16,17,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[8,16,64,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x2000000]
def s20_QM:List Nat:=[1,2,4,32,0x100,0x400,0x10000,0x20000,0x100000,0x200000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s20_C16:=toC16 s20_t.cuts
def s20_K16:=toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 29 29 0xffff 16 16 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s20_PM s20_QM s20_C16 s20_K16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (65540,7) else (63,7)) else (65536,6)) else (bif bt v 5 then (33,6) else (32,6))) else (bif bt v 4 then (bif bt v 5 then (31,6) else (21,6)) else (bif bt v 5 then (12,6) else (7,6)))) else (bif bt v 3 then (bif bt v 4 then (29,5) else (24,5)) else (bif bt v 4 then (20,5) else (14,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (13,5) else (10,5)) else (bif bt v 4 then (9,5) else (6,5))) else (bif bt v 3 then (11,4) else (3,4)))) else (bif bt v 1 then (bif bt v 2 then (65544,3) else (65542,3)) else (bif bt v 2 then (65541,3) else (65537,3))))
def s20s:=Packed.states g_in5 g_bank 11
def s20h:=Packed.hints s20_code
def s20_d_3:=s20s 1 [0x317182ba64]
set_option maxHeartbeats 0 in
theorem s20_l_3:LevelN true s20_T 3 s20_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s20h 0 29 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide+kernel)
def s20_x_3:=toC16 s20_d_3
set_option maxHeartbeats 0 in
theorem s20_n_3:1=s20_d_3.length:=rfl
def s20_d_4:=s20s 9 [0x3f13f93bf161816284,0x1f62ba6cfc5860aea1,0xc62e30cc62e2ba5cfc,0xea27a13f0c15dc884f,0xfc3057514509f860a]
set_option maxHeartbeats 0 in
theorem s20_l_4:LevelN true s20_T 4 s20_d_4:=levelStep_fast (nl:=1) (nx:=s20_x_3) (s20h 2 29 [0x3f8]) s20_cfg s20_l_3 s20_n_3 rfl (by decide+kernel)
def s20_x_4:=toC16 s20_d_4
set_option maxHeartbeats 0 in
theorem s20_n_4:9=s20_d_4.length:=rfl
def s20_d_5:=s20s 35 [0x377e1b5277e2c1627c,0xcdf8b0ae9f3f0c0b1,0x7d93bf162c73b7e2c3,0xf857721f3f18b97bf0,0xbbf0c453367e1990cd,0x9f857513cf9f860ae9,0x8575144f9f984c574f,0x30574d9f9854574f9f,0x6efc47e5efc47a4efc,0x96bf0c2c9337e0c518,0x396495bf22a97bf165,0xe4572d7e4552c73b16,0x960b13cfe4572c9397,0xb0c0b13a9611d2a876,0x4591f961932b93f8fc,0x1da47e5b2c8b65e]
set_option maxHeartbeats 0 in
theorem s20_l_5:LevelN true s20_T 5 s20_d_5:=levelStep_fast (nl:=9) (nx:=s20_x_4) (s20h 29 29 [0x4dc200979e0bbef6d8,0xb18d4a81060bcf1f40,0x79]) s20_cfg s20_l_4 s20_n_4 rfl (by decide+kernel)
def s20_x_5:=toC16 s20_d_5
set_option maxHeartbeats 0 in
theorem s20_n_5:35=s20_d_5.length:=rfl
abbrev s20L6:=LevelN true s20_T 6
theorem s20g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s20_T 5 29 29 35 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s20_PM s20_QM s20_C16 s20_K16 s20_t.perms s20_x_5 Wp hs=true):s20L6 Wp:=levelStep_fast (nl:=35) (nx:=s20_x_5) hs s20_cfg s20_l_5 s20_n_5 rfl h
def s20d6_0:=s20s 40 [0xf642f7e2c5efc1625e,0x574bdf914cb9fb317b,0xbdf886cbdf8574b9f8,0x13bf0c277e185efcf0,0x56fc58e5efd60bdfa4,0xc59256fc5925efc58e,0xbe1da1625b2c1625df,0xf3191f88e8fc2c4474,0x9cd8fc6d47e16236a5,0x9ce8fcb662e8c0b12f,0x58615cb1c2f876962f,0x876e42f9408fc3ec7e,0x18de62f0ea8fc6642b,0x7cc7e63a3f31b1f]
set_option maxHeartbeats 0 in
theorem s20l6_0:s20L6 s20d6_0:=s20g6 (s20h 103 29 [0x50fe8eed8a31bc31e8,0x14791265e5dca3746c,0xd32b34ba2283434344,0x80448d9c680a2c6818,0xabdc7388638c5cc572,0xf28d359c91c856a612,0xbd43f464c29999b492,0x99b642bc]) (by decide+kernel)
def s20d6_1:=s20s 18 [0x1f8c08fc8fc7e47a3f,0xc7e63e3f0ed785b20d,0xf1f0478c2f22d8f864,0x147e18a30be1723f08,0xec2e3e0c11e8608fc3,0x1658ecb2c7]
set_option maxHeartbeats 0 in
theorem s20l6_1:s20L6 s20d6_1:=s20g6 (s20h 27 46 [0xfad75bf4e8a597e656,0x572194a01f3e610078,0xc9f5cc0e4a3b]) (by decide+kernel)
def s20_d_6:=(s20d6_0 ++ s20d6_1)
theorem s20_l_6:s20L6 s20_d_6:=(LevelN_append s20l6_0 s20l6_1)
def s20_x_6:=toC16 s20_d_6
set_option maxHeartbeats 0 in
theorem s20_n_6:58=s20_d_6.length:=by decide+kernel
def s20_d_7:=s20s 14 [0xf907e587e1623ffc3e,0xfde0fc86c7f987f787,0xf0d71f8c1f9c1f8768,0xb03f903]
set_option maxHeartbeats 0 in
theorem s20_l_7:LevelN true s20_T 7 s20_d_7:=levelStep_fast (nl:=58) (nx:=s20_x_6) (s20h 106 29 [0x4f51b3a8d2db6db6e8,0x91b8a9b4e88610da63,0x23c0bf4d3a096086a8,0x2b4d109d02180b6559,0x453a34dd08e80e514c,0x2b0c170825cd203214,0x24e9426e1248ab0ba7,0x36b86a6208a224814c,0x16a6cfa0a0ad]) s20_cfg s20_l_6 s20_n_6 rfl (by decide+kernel)
def s20_x_7:=toC16 s20_d_7
set_option maxHeartbeats 0 in
theorem s20_n_7:14=s20_d_7.length:=rfl
def s20_d_8:=s20s 1 [31]
set_option maxHeartbeats 0 in
theorem s20_l_8:LevelN true s20_T 8 s20_d_8:=levelStep_fast (nl:=14) (nx:=s20_x_7) (s20h 11 29 [0x36db69c544c]) s20_cfg s20_l_7 s20_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 9 := lowSearch s20_B s20_l_8 (by decide +kernel)

def s21_T:Nat:=0x2efa2efa2efa2efa
def s21_R:List Nat:=[0,1,2,3]
def s21_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0x4444444444444444,3,[2,3],false):=mkSlice (w:=2) s21_B s0_B s0_L (by decide+kernel)
theorem s21_s_1:SliceProp true s21_R s21_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s21_B s2_B s2_L (by decide+kernel)
theorem s21_s_2:SliceProp true s21_R s21_T (0xff00ff00ff00ff00,3,[0,1,2],false):=mkSlice (w:=8) s21_B s6_B s6_L (by decide+kernel)
def s21_Z:List SliceD:=[(0x4444444444444444,3,[2,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s21_s_0
 · exact s21_s_1
 · exact s21_s_2
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13],[0,2,8,12,14,15])
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800,0x2000]
def s21_QM:List Nat:=[1,4,0x100,0x1000,0x4000,0x8000]
def s21_C16:=toC16 s21_t.cuts
def s21_K16:=toC16 (s21_t.kws.map mkKwM)
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 3 3 63 10 6 64 0x41041041041041 0xfffffffffffffff s21_PM s21_QM s21_C16 s21_K16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s21s:=Packed.states g_in4 g_bank 11
def s21h:=Packed.hints s21_code
def s21_d_3:=s21s 2 [0x5c109256191092c]
set_option maxHeartbeats 0 in
theorem s21_l_3:LevelN true s21_T 3 s21_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s21h 0 3 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide+kernel)
def s21_x_3:=toC16 s21_d_3
set_option maxHeartbeats 0 in
theorem s21_n_3:2=s21_d_3.length:=rfl
def s21_d_4:=s21s 3 [0x1e0fdc1f1091d]
set_option maxHeartbeats 0 in
theorem s21_l_4:LevelN true s21_T 4 s21_d_4:=levelStep_fast (nl:=2) (nx:=s21_x_3) (s21h 2 3 [6]) s21_cfg s21_l_3 s21_n_3 rfl (by decide+kernel)
def s21_x_4:=toC16 s21_d_4
set_option maxHeartbeats 0 in
theorem s21_n_4:3=s21_d_4.length:=rfl
def s21_d_5:=s21s 1 [15]
set_option maxHeartbeats 0 in
theorem s21_l_5:LevelN true s21_T 5 s21_d_5:=levelStep_fast (nl:=3) (nx:=s21_x_4) (s21h 2 3 [2]) s21_cfg s21_l_4 s21_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T:Nat:=0x88b888b888b888b8
def s22_R:List Nat:=[0,1,2,3]
def s22_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f0,3,[3,1,0],true):=mkSlice (w:=4) s22_B s6_B s6_L (by decide+kernel)
def s22_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[3,1,0],true)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s22_s_0
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[8,16,32,0x80,0x800,0x8000]
def s22_QM:List Nat:=[1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s22_C16:=toC16 s22_t.cuts
def s22_K16:=toC16 (s22_t.kws.map mkKwM)
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s22_PM s22_QM s22_C16 s22_K16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (_:Nat):Nat×Nat:=(65536,65536)
def s22s:=Packed.states g_in4 g_bank 11
def s22h:=Packed.hints s22_code
def s22_d_3:=s22s 1 [15]
set_option maxHeartbeats 0 in
theorem s22_l_3:LevelN true s22_T 3 s22_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s22h 0 1 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T:Nat:=0x8f808f808f808f8
def s23_R:List Nat:=[0,1,2,3]
def s23_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s23_B s6_B s6_L (by decide+kernel)
def s23_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s23_s_0
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[],[[]],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[8,16,32,64,0x80,0x800]
def s23_QM:List Nat:=[1,2,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s23_C16:=toC16 s23_t.cuts
def s23_K16:=toC16 (s23_t.kws.map mkKwM)
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s23_PM s23_QM s23_C16 s23_K16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (_:Nat):Nat×Nat:=(65536,65536)
def s23s:=Packed.states g_in4 g_bank 11
def s23h:=Packed.hints s23_code
def s23_d_3:=s23s 1 [15]
set_option maxHeartbeats 0 in
theorem s23_l_3:LevelN true s23_T 3 s23_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s23h 0 1 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T:Nat:=0x8f8fbc808f8fbc8
def s24_R:List Nat:=[0,1,2,3,4]
def s24_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0x1010101010101010,3,[3,4],false):=mkSlice (w:=4) s24_B s0_B s0_L (by decide+kernel)
theorem s24_s_1:SliceProp true s24_R s24_T (0xcc00cc00cc00cc00,3,[0,2,4],false):=mkSlice (w:=10) s24_B s6_B s6_L (by decide+kernel)
theorem s24_s_2:SliceProp true s24_R s24_T (0xf000f000f000f00,3,[4,1,0],true):=mkSlice (w:=8) s24_B s6_B s6_L (by decide+kernel)
theorem s24_s_3:SliceProp true s24_R s24_T (0xcccc0000cccc0000,3,[0,2,3],false):=mkSlice (w:=18) s24_B s6_B s6_L (by decide+kernel)
theorem s24_s_4:SliceProp true s24_R s24_T (0xf0f00000f0f,3,[0,3,1],false):=mkSlice (w:=0) s24_B s12_B s12_L (by decide+kernel)
theorem s24_s_5:SliceProp true s24_R s24_T (0x2020202020202020,3,[3,4],false):=mkSlice (w:=5) s24_B s0_B s0_L (by decide+kernel)
theorem s24_s_6:SliceProp true s24_R s24_T (0x555500005555,3,[2,3,1],false):=mkSlice (w:=0) s24_B s12_B s12_L (by decide+kernel)
theorem s24_s_7:SliceProp true s24_R s24_T (0xaaaa0000aaaa0000,3,[1,2,3],false):=mkSlice (w:=17) s24_B s6_B s6_L (by decide+kernel)
theorem s24_s_8:SliceProp true s24_R s24_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false):=mkSlice (w:=0) s24_B s22_B s22_L (by decide+kernel)
theorem s24_s_9:SliceProp true s24_R s24_T (0xffff0000ffff0000,4,[0,1,2,3],false):=mkSlice (w:=16) s24_B s23_B s23_L (by decide+kernel)
theorem s24_s_10:SliceProp true s24_R s24_T (0xffff0000ffff,4,[3,1,0,2],false):=mkSlice (w:=0) s24_B s16_B s16_L (by decide+kernel)
theorem s24_s_11:SliceProp true s24_R s24_T (0x2222222222222222,4,[2,3,4],false):=mkSlice (w:=1) s24_B s11_B s11_L (by decide+kernel)
theorem s24_s_12:SliceProp true s24_R s24_T (0x5555555555555555,6,[2,1,3,4],false):=mkSlice (w:=0) s24_B s14_B s14_L (by decide+kernel)
theorem s24_s_13:SliceProp true s24_R s24_T (0xa0a0a0a0a0a0a0a0,4,[1,3,4],false):=mkSlice (w:=5) s24_B s2_B s2_L (by decide+kernel)
theorem s24_s_14:SliceProp true s24_R s24_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false):=mkSlice (w:=1) s24_B s21_B s21_L (by decide+kernel)
def s24_Z:List SliceD:=[(0x1010101010101010,3,[3,4],false),(0xcc00cc00cc00cc00,3,[0,2,4],false),(0xf000f000f000f00,3,[4,1,0],true),(0xcccc0000cccc0000,3,[0,2,3],false),(0xf0f00000f0f,3,[0,3,1],false),(0x2020202020202020,3,[3,4],false),(0x555500005555,3,[2,3,1],false),(0xaaaa0000aaaa0000,3,[1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xffff0000ffff0000,4,[0,1,2,3],false),(0xffff0000ffff,4,[3,1,0,2],false),(0x2222222222222222,4,[2,3,4],false),(0x5555555555555555,6,[2,1,3,4],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s24_s_0
 · exact s24_s_1
 · exact s24_s_2
 · exact s24_s_3
 · exact s24_s_4
 · exact s24_s_5
 · exact s24_s_6
 · exact s24_s_7
 · exact s24_s_8
 · exact s24_s_9
 · exact s24_s_10
 · exact s24_s_11
 · exact s24_s_12
 · exact s24_s_13
 · exact s24_s_14
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(12,[(1,1,3)]),(14,[(0,1,3)]),(14,[(0,2,3)]),(12,[(2,2,3)]),(12,[(1,2,3)]),(14,[(3,2,3)]),(12,[(1,1,3),(0,4,0)]),(14,[(0,1,3),(1,4,0)]),(14,[(0,1,3),(0,2,3)]),(12,[(2,2,3),(1,1,3)])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[],[[]],[3,6,7,8,9,11,12,13,14,15,19,20,21,22,23,27],[0,1,2,4,5,10,16,17,18,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[8,64,0x80,0x100,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x8000000]
def s24_QM:List Nat:=[1,2,4,16,32,0x400,0x10000,0x20000,0x40000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s24_C16:=toC16 s24_t.cuts
def s24_K16:=toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 25 25 0xffff 16 16 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s24_PM s24_QM s24_C16 s24_K16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (65539,9) else (316,9)) else (bif bt v 8 then (275,9) else (267,9))) else (bif bt v 7 then (bif bt v 8 then (263,9) else (261,9)) else (bif bt v 8 then (260,9) else (205,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (189,9) else (155,9)) else (bif bt v 8 then (138,9) else (118,9))) else (bif bt v 7 then (bif bt v 8 then (114,9) else (113,9)) else (bif bt v 8 then (108,9) else (80,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (68,9) else (52,9)) else (bif bt v 8 then (49,9) else (35,9))) else (bif bt v 7 then (bif bt v 8 then (32,9) else (31,9)) else (bif bt v 8 then (29,9) else (27,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (22,9) else (21,9)) else (280,8)) else (bif bt v 7 then (278,8) else (277,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (181,8) else (180,8)) else (bif bt v 7 then (167,8) else (94,8))) else (bif bt v 6 then (bif bt v 7 then (78,8) else (54,8)) else (bif bt v 7 then (34,8) else (33,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (30,8) else (28,8)) else (bif bt v 7 then (26,8) else (0,8))) else (bif bt v 6 then (18,7) else (17,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (16,7) else (15,7)) else (bif bt v 6 then (14,7) else (13,7))) else (bif bt v 5 then (bif bt v 6 then (12,7) else (8,7)) else (9,6))) else (bif bt v 4 then (bif bt v 5 then (2,6) else (1,6)) else (65543,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (11,5) else (10,5)) else (bif bt v 4 then (7,5) else (6,5))) else (bif bt v 3 then (bif bt v 4 then (5,5) else (3,5)) else (65541,4)))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65537,4) else (4,4)) else (65544,3)) else (bif bt v 2 then (65542,3) else (65536,3))))
def s24s:=Packed.states g_in5 g_bank 11
def s24h:=Packed.hints s24_code
def s24_d_2:=s24s 2 [0x50a1b6600d92839060,24]
set_option maxHeartbeats 0 in
theorem s24_l_2:LevelN true s24_T 2 s24_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s24h 0 25 [0]) s24_cfg (LevelN_nil true s24_T 1) rfl rfl (by decide+kernel)
def s24_x_2:=toC16 s24_d_2
set_option maxHeartbeats 0 in
theorem s24_n_2:2=s24_d_2.length:=rfl
def s24_d_3:=s24s 11 [0xe0d9b921001b250658,0x12082345e0d9159345,0xa0e4192f06c8db9a2f,0x6de44014286d96020c,0x6cd03aa0836cd03010,0x19f0a14c4172083]
set_option maxHeartbeats 0 in
theorem s24_l_3:LevelN true s24_T 3 s24_d_3:=levelStep_fast (nl:=2) (nx:=s24_x_2) (s24h 4 25 [0x3ffdffe]) s24_cfg s24_l_2 s24_n_2 rfl (by decide+kernel)
def s24_x_3:=toC16 s24_d_3
set_option maxHeartbeats 0 in
theorem s24_n_3:11=s24_d_3.length:=rfl
abbrev s24L4:=LevelN true s24_T 4
theorem s24g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s24_T 3 25 25 11 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s24_PM s24_QM s24_C16 s24_K16 s24_t.perms s24_x_3 Wp hs=true):s24L4 Wp:=levelStep_fast (nl:=11) (nx:=s24_x_3) hs s24_cfg s24_l_3 s24_n_3 rfl h
def s24d4_0:=s24s 40 [0x2f06c82345e0d9b878,0xb2f120972f06c8649e,0x78bc1b320d978606c9,0x872b8c365a0f90d9b8,0x2d06cdc90720d70d9b,0x92e06c82906a0d9159,0x6dcb41b24865a0b90d,0x92cd2d06c922970364,0x904324b4c3a2025a0d,0xb978c84b97811cf9b0,0xcbd7020e421020ca0c,0xc90410688bc1062b26,0xc93c5e23b083365e0,0x3365e0830b3365e241,0x4e0f93212e5e1b708,0x7cc3e3e188be4e45d9,0x665a6251f3118f9884,0x88096891c304b848e1,0x4610c92d313]
set_option maxHeartbeats 0 in
theorem s24l4_0:s24L4 s24d4_0:=s24g4 (s24h 21 25 [0x97945f4f4fc5674545,0x4bcacece2fe7a7e41]) (by decide+kernel)
def s24d4_1:=s24s 40 [0x4f9d18a47c1f27425c,0xcf27065967972e0608,0xc109f36167c8270c2,0x5a3e62b1f0c4632702,0x19e42e3188f98bc7cc,0x6de43c06d880e43c3,0xdbc960e83036f21d01,0xf0c0db365e041b6680,0x3c120822d0ea86d972,0xa86020db35065820db,0x9702e436cb80836e41,0xb65a2430db2d06d968,0x88096891436cb836e1,0x17c2852d023232d191,0xf065fc048819f01644,0x1d5f808d57811d19aa,0xe66a467904e188ca4e,0xf96352e7c043]
set_option maxHeartbeats 0 in
theorem s24l4_1:s24L4 s24d4_1:=s24g4 (s24h 21 31 [0xafe6717eab3ebfabd5,0x5d9f5e6fe57d65eb]) (by decide+kernel)
def s24d4_2:=s24s 38 [0x19648208f01964825c,0x7c041826a0b9f808d4,0x8f98ec7cc723e6371f,0x8242e5c2170b32d31e,0x33931f8f8404e94b41,0xd32716986496b21e0b,0xf1e0b335169c8270c2,0x2e07cb209711a6413a,0xf99147cc863e0cb461,0x61722b6556491f3238,0x298ad86095456c2cca,0x712c43a12e7115b1b7,0x825c2ccd212e18e3ea,0xcd28da0897791ac9b7,0x91c84c7d48e0830425,0x1c8238c2852394390e,20]
set_option maxHeartbeats 0 in
theorem s24l4_2:s24L4 s24d4_2:=s24g4 (s24h 8 28 [0x1ce6fa94b597e]) (by decide+kernel)
def s24_d_4:=(s24d4_0 ++ (s24d4_1 ++ s24d4_2))
theorem s24_l_4:s24L4 s24_d_4:=(LevelN_append s24l4_0 (LevelN_append s24l4_1 s24l4_2))
def s24_x_4:=toC16 s24_d_4
set_option maxHeartbeats 0 in
theorem s24_n_4:118=s24_d_4.length:=by decide+kernel
abbrev s24L5:=LevelN true s24_T 5
theorem s24g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s24_T 4 25 25 118 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s24_PM s24_QM s24_C16 s24_K16 s24_t.perms s24_x_4 Wp hs=true):s24L5 Wp:=levelStep_fast (nl:=118) (nx:=s24_x_4) hs s24_cfg s24_l_4 s24_n_4 rfl h
def s24d5_0:=s24s 40 [0x45a0d9b85abc1b25c,0x1ae1b25e181b25e0d9,0x2c7c1b360bc1b320bc,0xe3e1010832d3268f99,0x2f1cf97032420cb473,0xcbc0820cd97ae0419f,0xc1921067cbc1062626,0x664a78bc19210678b,0x41c8365e181066cbc1,0x11f190dc2f3278faf0,0x21065c0f9b81067c32,0x720ec1af7020cec1f,0x10618f20ecca23eb81,0x592f0658419711747c,0x45f1f02083906e0831,0x3020c4c4dc4761065e,0xf0418599782e420cb8,0x2430832]
set_option maxHeartbeats 0 in
theorem s24l5_0:s24L5 s24d5_0:=s24g5 (s24h 71 25 [0x2cbf9539517985245e,0x2a494a44918cbf3a17,0x7f26decf17b3f231a7,0x157e613b39d165f6f6,0xb89bf8ae32e2eaf579,0xbcbc9293802c3c4e00,0x5273]) (by decide+kernel)
def s24d5_1:=s24s 40 [0x7891420cb836e1065e,0x472f0c2472f1668419,0x247b05e247905e0d72,0x7832427cb420213e5a,0xdc09f3e1d08f8e86e1,0xee13e5e0f909f2e07c,0x5ee04f9d827c84cbc1,0x97994c7d7027e41d83,0x2f04f863c83b10e84f,0xb0413e7c2cf1f16782,0x27c564bc19613e5c0c,0x413f20dc30104f9b8,0x989b88ec27cbc8c63e,0x9f2f04f859978604f8,0xc27cbc18213e5c2430,0x6de42e16684f9786d,0xdb2f020db2d5e0db2e,0xd70db2f0c0]
set_option maxHeartbeats 0 in
theorem s24l5_1:s24L5 s24d5_1:=s24g5 (s24h 53 59 [0xbffc9139c4e1584a4e,0x11e5f0479fef5efdfc,0xf18b8e0d6bd83c03d5,0x7f920d5c792af2af2a,0x110b08]) (by decide+kernel)
def s24d5_2:=s24s 40 [0xaa3e0dbb05e0db905e,0xbe080e43d1619f0ecc,0x918f8c8f217be08096,0x3b0cf990edf01643d1,0xc92d5ef808d5f3258,0xe17af0cf86e4651f7c,0x357c1f32f2338f8757,0xcfc2e7ccd20ddf0166,0x97f0b8cb23e6571f07,0x8f0197f011e8e8c7c1,0x32d7c043de780cbf80,0xc0520d433e0235023a,0x5a25e0b9f85e65b1f7,0x5af81825ef84865af8,0x842e5ef848a5ef836e,0x1ae42e5e1]
set_option maxHeartbeats 0 in
theorem s24l5_2:s24L5 s24d5_2:=s24g5 (s24h 72 92 [0x228dcdcbafd83c83d5,0x5484e210043fc4654a,0x12d5308918024a755,0xca42b8f3c9ce66e116,0xd425ea709c2b8c0f73,0xf56a4e1488449c292b,0x44a3549c8f]) (by decide+kernel)
def s24d5_3:=s24s 40 [0xba3e217b05e217905e,0x2f1e1f52f161878ecc,0x80e43c7a3a51f1d2e4,0x72f1439e2f0809e2d0,0x43d60ec3321e3b1e32,0x93c7a2d31f5e2d32f6,0x7861e370649e2d5e0c,0x91f0ea9e2f5e3d20dd,0x7331e906e1f33c5e46,0xe4f17832cf1703e4f1,0x178b44f178f0599682,0xd8808ec914f178304f,0x7e423209e71a3f0c91,0xc23f0cb1e87c8f597c,0x9fc7e311bc9ec]
set_option maxHeartbeats 0 in
theorem s24l5_3:s24L5 s24d5_3:=s24g5 (s24h 29 114 [0xc2252fb3d17ddf2ffa,0x6053e5e2a01e288e19,0xe2f67f90]) (by decide+kernel)
def s24d5_4:=s24s 40 [0xc65728990572891857,0xad954a25994ae512c,0xb8c15b2b8ad86394cb,0xb05715b90570d715b2,0x9c56cae2b67325715b,0x15b66b2b8adb3495d9,0xb04f249184f249044b,0x3c9251c49e8e23f249,0x731fde1f126924b369,0x9e3e3209e1ae3e24f4,0x7388f8a3993d9bc7c4,0x974b0c0973a960970c,0xb9e6f020973c84b8fa,0x73686484b966f06484,0x5cb77825e41b6f0c09,0xb9e425c31e41cc8742,0x73586584b96432c104,0x825e41ac60209]
set_option maxHeartbeats 0 in
theorem s24l5_4:s24L5 s24d5_4:=s24g5 (s24h 29 129 [0x64e40447a4263d4b39,0x3cf31e11172ccf015d,0x155c665]) (by decide+kernel)
def s24d5_5:=s24s 40 [0x5996c2e425cba8da3f,0xe48612e5b6711f84b8,0x972d86084b9751ac7,0xf491425cbace63f1b7,0x962132b963292cb3a8,0xf52b9621d2bdc1f52b,0x8e311d4ae8ea3f0c71,0xce9c613d9dc77607d4,0x52d0808fb968ea6413,0x1c873186525b10119,0x4793d23b880e43d5c1,0x8f25a4771012d080e4,0x95ca1ee15d9e476202,0x67b1d9438c27943863,0xc8750464e4fb864e57,0x42132b87be42b87cdc,6]
set_option maxHeartbeats 0 in
theorem s24l5_5:s24L5 s24d5_5:=s24g5 (s24h 30 137 [0xd447b5e90b89604bdd,0xc4516101e29b61af30,0x15e63135cdcdc]) (by decide+kernel)
def s24d5_6:=s24s 40 [0x590ce50a3f21dc857,0xc6640ff3a90a8c2b8c,0x3e8f4b37215f205995,0xe1928fa5a0c947b2d3,0xd72419ca0c7f783dc9,0x5de15927de0cb046db,0xd93c754113ef064823,0x947f3d0ea89893ef11,0x28fe5a67f0c92d5e0c,0xc606492c32c324b219,0x408fc619296c326412,0x7278c48127de0b327a,0x9d58c2ba41c823de1b,0x3127821f32790ad82b,0x23bcc4fcc2b24f1f31,0xf03e521cb81f290a5c,0x3e6e2449]
set_option maxHeartbeats 0 in
theorem s24l5_6:s24L5 s24d5_6:=s24g5 (s24h 38 140 [0x4bf9a988b200f7564e,0x36fbd16401bf3afcc9,0x4ac779652fb3ee4553,0xf579b15d3cad98595c,10]) (by decide+kernel)
def s24d5_7:=s24s 40 [0x1f29125c0f9b89167c,0xe9628639643e522cb8,0x9ed063d6811e962c82,0xee16895da147642720,0x241cc8e6415ee06095,0x3c619593d23c7e91b7,0xd721d23b438f48f641,0xb81969225c48f90570,0xcb81960924cf819648,0xcb26865a4997032c65,0x38f7c82e865c8268c0,0xb9044f6891da4a8c2,0x2f209e083049e92e3f,0xfc35c8e4ae75b20ae9,0x372d5178c2d52796a8,0x1a2c7a5aa]
set_option maxHeartbeats 0 in
theorem s24l5_7:s24L5 s24d5_7:=s24g5 (s24h 21 65 [0xf3fdfef2e5a021866e,0xd7e3e02386d406b056,0xd56]) (by decide+kernel)
def s24d5_8:=s24s 2 [0xd1a3b2d5904f]
set_option maxHeartbeats 0 in
theorem s24l5_8:s24L5 s24d5_8:=s24g5 (s24h 0 25 [0]) (by decide+kernel)
def s24_d_5:=(((s24d5_0 ++ s24d5_1) ++ (s24d5_2 ++ s24d5_3)) ++ ((s24d5_4 ++ s24d5_5) ++ (s24d5_6 ++ (s24d5_7 ++ s24d5_8))))
theorem s24_l_5:s24L5 s24_d_5:=(LevelN_append (LevelN_append (LevelN_append s24l5_0 s24l5_1) (LevelN_append s24l5_2 s24l5_3)) (LevelN_append (LevelN_append s24l5_4 s24l5_5) (LevelN_append s24l5_6 (LevelN_append s24l5_7 s24l5_8))))
def s24_x_5:=toC16 s24_d_5
set_option maxHeartbeats 0 in
theorem s24_n_5:322=s24_d_5.length:=by decide+kernel
abbrev s24L6:=LevelN true s24_T 6
theorem s24g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s24_T 5 25 25 322 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s24_PM s24_QM s24_C16 s24_K16 s24_t.perms s24_x_5 Wp hs=true):s24L6 Wp:=levelStep_fast (nl:=322) (nx:=s24_x_5) hs s24_cfg s24_l_5 s24_n_5 rfl h
def s24d6_0:=s24s 40 [0x790bc5820cbc1b23e,0x4b97820cb97820cbc1,0x4197820f317820c86,0xf020832f04186397ae,0x65e181065e0831312,0x10760bc10720bc1ae1,0x7f2178b04f97891c7c,0x97827f317af04f9782,0x9f2f04f86397ae04f,0xe1813e5e09f1312f02,0x60bc13f20bc1ae13e5,0x90bc5be17836c7c13f,0x2e17be662f5ef85ef9,0x45af808bdf031cbdf,0xe17be1c2d7c1312f7c,51]
set_option maxHeartbeats 0 in
theorem s24l6_0:s24L6 s24d6_0:=s24g6 (s24h 181 25 [0x95da493c54eec52492,0xe2f17924b82a9d3be4,0x4f159c3f1489119c2f,0x63a7b056497d487894,0x9b8abbbca48fcf52f2,0xbf8d477daf17495e8a,0xfbca92d74af7c92491,0x1fa9a9321ba8f6ba43,0xa26e3c2461c890eabc,0xd592ab724924e40fd3,0x4b3e6ae7c955b87960,0x290954ffb3d3926e6e,0xa5f7defabc4f9f7b91,0x3a989299f8fb707432,3]) (by decide+kernel)
def s24d6_1:=s24s 40 [0xe582f7c905e0d7f85e,0xd90f178b1e2f10b8fb,0x7ae1e2f663c5ebc78b,0x784c4bc08f178f0639,0xe905e0d73c5e1878bc,0xf12f1fb478fcf582f1,0x6f006396c8447ed223,0xd2c1625dc120be0b01,0xfda4c7e23a3fbc1625,0x3f181625f46f1f8da8,0x5b1b8ad8fca246e512,0x78f88fc9245e4923f1,0xbc12e5d2c12e5d1f11]
set_option maxHeartbeats 0 in
theorem s24l6_1:s24L6 s24d6_1:=s24g6 (s24h 186 104 [0x8d15023001162bf5e,0xc0238010e2380f8398,0x100480023c00e639aa,0xa0a04a0024c0124009,0x320098004b80258012,0x27401381be04d0281,0x8401400a04f802783b,0xbf9814800a30051002,0x7f16e0530029415,0x548f60440601f83015,0x2a807023c1408100,0x702ac30144009c004a,0x8f1ca056002405799c,0xe0518a812219be0568,0x16c04e80248015c0b6,0x5886b01600b602bc,0xcc301603db015e00b2,0xfee976eec05908f502,0x2dc016c1bdda92dae,0xb91902dc01701a90e5,0x5e002ec64b6817400,0x60002fc16d02f877f2,0xbe1dfc818400c100,0x640c60062803100186,0xc819400c900640031c,0xfb7206602c0cb00638,0xa3fc81a000cf006701,0xa800d31df034801a21,0x6b04f2c3f6bb035401,0x6d0036401b000d700,0x66]) (by decide+kernel)
def s24d6_2:=s24s 40 [0xcbe0825cb612e18e5b,0x5e417c35c25cbe3025,0x971fb4a8fc25ec17c2,0x8ff20fda6c7ed323f6,0x25f2c2125d69f1fb4e,0x2c2265e109905f1821,0xb5c2b96c85d2c1465e,0xb0c2fb508fcb06395c,0xe1f63f2d60ae58615c,0xc3f32d1f8fa8fda8c7,0x79d48fce9c5e74e3f2,0x1865e5fc865e5d3a91,0xc85e1f7c85e32f905f,0x329c85b195]
set_option maxHeartbeats 0 in
theorem s24l6_2:s24L6 s24d6_2:=s24g6 (s24h 123 219 [0xe073592b13efa04ece,0x23c3c66228a27072a4,0xe967c522395340683d,0x9540e0f09889e2e958,0x94bb8ef9cd0c510d61,0x24e792ee75d4cfbe53,0x91f4f921cacef9e391,0x96d4b27e4fb564765d,0xce7d288e682c27e5f8,0x5a236202de4b405bc9,0x9330729eea7b26c054,9]) (by decide+kernel)
def s24d6_3:=s24s 40 [0x390b620390be6523b,0xf2811f8808ec4047e2,0x42fb528fcc9c7e50e3,0xbf9031caf73215ee6,0xc15c6642b8cc85f059,0xee61f9ca8fda9c7f92,0xf23e97af23d97af5a2,0xde045fbd70bf7b3176,0x6497ef09893ef0227,0xc91dde0c92d8648fef,0xc30be64a3bbc64a5b0,0x8ea8fef4827de184fb,0xeac6e7563f4831f]
set_option maxHeartbeats 0 in
theorem s24l6_3:s24L6 s24d6_3:=s24g6 (s24h 198 236 [0x8c81f42a4ff3207c8e,0x207e003ec240f8007b,0x2e07f003f465a9cfd3,0x529503fc374a962907,0xdaa608105608080400,0xa6d8abf9fd18081857,0x8309f820000fa194f,0x3608080424021037e,0x873fefd34ff57ec085,0xc10c09040826c07c82,0x7f04386fc10d14267,0x8cbb0440767cf3010f,0x630d9d822432efa088,0xff30f04502b2efe6fa,0xc51ab2da5a266ebd2c,0x13c11717f2db1fe264,0x8d8310608d05f8232,0x329e56279992bd30c6,0x8e030875293de5cef,0x332069e56022401110,0x2023e011e008e8a946,0x93046f2024201200c5,0xb048c0244183941221,0x2417f27254eb0c0194,0x3a824c012505824001,0x4e012119879292617e,0xb411b008c8ec89d202,0x94068250012705b7a5,0]) (by decide+kernel)
def s24d6_4:=s24s 40 [0xc976f0fc8546e42a3f,0xac10c97c610c97f310,0x548fc6673178c6f317,0xf05989e3e63f2d71fb,0xb348278ccc4fcc2624,0x6e17ee243979216e17,0x91e87cdc2e87c8fc3e,0x1cb658a3db858a5d0f,0xab1f87b8fc31c7f703,0x86ee16c84c7ed5a3f6,0x920af72417c35ee15c,0xa3f21b905f21b185fb,0x32b179958fc8f45e47,0xd5e18e5e]
set_option maxHeartbeats 0 in
theorem s24l6_4:s24L6 s24d6_4:=s24g6 (s24h 139 268 [0x997609480104a4716d,0x2460a02094004405c,0x7d2dbdcbbeb16504a4,0x3412b0095062f34248,0xb0096804b0122304a8,0xc0970cdb9203cd9812,0x4361c9803b7b025e32,0x25e012e194e4bf19b,0x6432423c6c098804c0,0x604d065dd920998c82,0x58db026801350c09a0,0xd7f51cc13609abeeb9,0xe317a32e609b84f6ac,0x7cd91827201380827,0x2700135098f5604e8,0x6c09e86bfe0413b19b,0x13f0d04f807976377e,0x801a0a002da5828018,0x1813f009f8682]) (by decide+kernel)
def s24d6_5:=s24s 40 [0xee0fdacc7ed6218e5e,0x47ed723f6b71fb5a8f,0x86b86395de06396c87,0xaf1f863c82b863c82f,0x3c905f18f0be41a3f3,0x2c117c1122f248822f,0xcb1e865822e8658fc3,0x4c4b63de3d043de5d0,0x1591fa4a8fc4c47e08,0x1482f8c044f0ed045b,0xf35d8fc64c7e0a413c,0x47ed7e2625e6bd1312,0xb23b1fb618fc10fdb0,0x382625]
set_option maxHeartbeats 0 in
theorem s24l6_5:s24L6 s24d6_5:=s24g6 (s24h 144 175 [0x982823a5677ca7b2d9,0xef006d86b90b9f6ad,0x83027201420582120,0x15d81430d1ea09f005,0x3de7d828832c06e0b7,0xe06e856b666c42828a,0xa202f01bc335e7791,0x23c0dd00a305b01450,0x47c0290320a387161,0x3ee0a50052435206f0,0x4db55a7dd414b0d593,0x2bcef0be964e0a606f,0x42829a0b9604b0022e,0xf829c00df00a48552b,0x52c263d414f00a603,0x56768d05442fc1500d,0xfb660380029413532b,0xa73a427697df7f7ffc,0x6c14d0d04b4023413d,0]) (by decide+kernel)
def s24d6_6:=s24s 35 [0x5a3f902624f182624f,0xf2391b91c8fceb46e7,0x5c8c2f9c905f0d7385,0x1663f181fe5f0b91f8,0x27c81f8c90571920be,0x613c35c617ec0fc658,0x1f9688fc35c615c35c,0xf0d7b0570d7904f243,0x36f20be91b20be1823,0x82f86b8fc60fc6dc7e,0x8a3fb120af62413ec4,0xb347e4]
set_option maxHeartbeats 0 in
theorem s24l6_6:s24L6 s24d6_6:=s24g6 (s24h 133 61 [0x2a41a582a41a937e6,0xa987f82a61aff054c3,0x72d5fe0a906d414f00,0xc43a05500224715348,0x341410c09053813b01,0x71802ac1405f1cdd04,0xe96ab0768248010e00,0x815600aa8055015b38,0x4e801582be9e82ae1,0x2b013022c57a0300e,0x568023074061150394,0x82a0013b04eac0e700,0x21d9b47ab3fc13d154,0x93003a0260468af406,0xd05505532d921cac0,0xf1581570d682ac0159,0xb41581d400ae00470e,0x1810f1d018c71382]) (by decide+kernel)
def s24_d_6:=((s24d6_0 ++ (s24d6_1 ++ s24d6_2)) ++ ((s24d6_3 ++ s24d6_4) ++ (s24d6_5 ++ s24d6_6)))
theorem s24_l_6:s24L6 s24_d_6:=(LevelN_append (LevelN_append s24l6_0 (LevelN_append s24l6_1 s24l6_2)) (LevelN_append (LevelN_append s24l6_3 s24l6_4) (LevelN_append s24l6_5 s24l6_6)))
def s24_x_6:=toC16 s24_d_6
set_option maxHeartbeats 0 in
theorem s24_n_6:275=s24_d_6.length:=by decide+kernel
def s24_d_7:=s24s 28 [0xf0fbe0f827c7c1063e,0xa3f0971f8588ff00fc,0xf9978fcb0fc4247e62,0x3f2191fde1fda1fe41,0xfc31c7e4363fb83fcc,0xf1311f8768fc10fde0,0x7f207e1ae3f183f383,0x160]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s24_l_7:LevelN true s24_T 7 s24_d_7:=levelStep_fast (nl:=275) (nx:=s24_x_6) (s24h 456 25 [0x49256fb5a4924b5f5b,0x492b7dad2496b4adf2,0x79256f5f66c92d76d2,0x92c96bb69249256f5a,0x2df6beeb38af3e53a4,0x879660303c997c9c45,0x489ebeb7dde492492b,0x29be0bf92792482489,0x7696f2492e13d3b4e6,0xeeebeadd9b27992f67,0x56e83c429be93613db,0x3a48ec651259fe48be,0x64fa8dba7afadf7797,0x114325c6afe7b395ce,0xc9a1ebf93c9c6dfbee,0xad24400c8f1ebeb7c6,0x924c9e348d65399e08,0xebeb7c6d250263c987,0x5c8c5f9322515f29c9,0xaa7e8490cd93a32b06,0x30072e94540a45e4b9,0xcb4196a3f7afadf1b,0x332346508d3ead2453,0x8b4e4f1338d9b274b5,0x5f5be37028b631e482,0xc82766c6760abcff27,0xc89a976332466b8cdf,0xac2678e4524dde30a5,0x186334076f0e760ca9,0x4a0c9c1fd9c8a519bb,0x60986749d610e324c6,0x589789a3a9d064d95a,0xea7b8d091a7c787a49,0x1a63e9e7dd736c6750,0x417109fb85a48d3899,0x47dda88c880b8a2131,0x38fcc3d1e1fca6c22,0x199e335c6720cf31a0,0xc9d2fc772646570cb9,0x913c511bc771e49726,0x7c54547c9c63c3cb43,0x83614f51b1ece34294,0xcbd187ce81bbd171a0,0xc506c53db6c22c6550,0x84]) s24_cfg s24_l_6 s24_n_6 rfl (by decide+kernel)
def s24_x_7:=toC16 s24_d_7
set_option maxHeartbeats 0 in
theorem s24_n_7:28=s24_d_7.length:=rfl
def s24_d_8:=s24s 1 [31]
set_option maxHeartbeats 0 in
theorem s24_l_8:LevelN true s24_T 8 s24_d_8:=levelStep_fast (nl:=28) (nx:=s24_x_7) (s24h 17 25 [0x1c924924924adf6b]) s24_cfg s24_l_7 s24_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 9 := lowSearch s24_B s24_l_8 (by decide +kernel)

def s25_T:Nat:=0xeefaeefaeefaeefa
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
def s25_Z:List SliceD:=[]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=fun _ h=>by cases h
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide)) (by decide+kernel)
def s25_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s25_QM:List Nat:=[1,4,0x100,0x1000]
def s25_C16:=toC16 s25_t.cuts
def s25_K16:=toC16 (s25_t.kws.map mkKwM)
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff s25_PM s25_QM s25_C16 s25_K16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (_:Nat):Nat×Nat:=(65536,65536)
def s25s:=Packed.states g_in4 g_bank 11
def s25h:=Packed.hints s25_code
def s25_d_3:=s25s 1 [15]
set_option maxHeartbeats 0 in
theorem s25_l_3:LevelN true s25_T 3 s25_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s25h 0 0 [0]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T:Nat:=0x3eefaee03eefaee
def s26_R:List Nat:=[0,1,2,3,4]
def s26_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,2,10),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
theorem s26_s_0:SliceProp true s26_R s26_T (0x1100110011001100,3,[2,4],false):=mkSlice (w:=8) s26_B s0_B s0_L (by decide+kernel)
theorem s26_s_1:SliceProp true s26_R s26_T (0xf0f00000f0f0000,4,[0,1,3],false):=mkSlice (w:=16) s26_B s2_B s2_L (by decide+kernel)
theorem s26_s_2:SliceProp true s26_R s26_T (0x3300330033003300,4,[0,2,4],false):=mkSlice (w:=8) s26_B s2_B s2_L (by decide+kernel)
theorem s26_s_3:SliceProp true s26_R s26_T (0x505000005050000,3,[1,3],false):=mkSlice (w:=16) s26_B s0_B s0_L (by decide+kernel)
theorem s26_s_4:SliceProp true s26_R s26_T (0x555500005555,3,[2,1,3],false):=mkSlice (w:=0) s26_B s12_B s12_L (by decide+kernel)
theorem s26_s_5:SliceProp true s26_R s26_T (0xffff0000ffff,4,[0,2,1,3],false):=mkSlice (w:=0) s26_B s25_B s25_L (by decide+kernel)
theorem s26_s_6:SliceProp true s26_R s26_T (0x5500550055005500,4,[2,1,4],false):=mkSlice (w:=8) s26_B s10_B s10_L (by decide+kernel)
theorem s26_s_7:SliceProp true s26_R s26_T (0x5555000055550000,4,[1,2,3],false):=mkSlice (w:=16) s26_B s10_B s10_L (by decide+kernel)
theorem s26_s_8:SliceProp true s26_R s26_T (0xf000f000f000f00,3,[0,4,1],false):=mkSlice (w:=8) s26_B s6_B s6_L (by decide+kernel)
theorem s26_s_9:SliceProp true s26_R s26_T (0xf0f0f0f0f0f0f0f,6,[0,4,1,3],false):=mkSlice (w:=0) s26_B s21_B s21_L (by decide+kernel)
theorem s26_s_10:SliceProp true s26_R s26_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false):=mkSlice (w:=4) s26_B s19_B s19_L (by decide+kernel)
theorem s26_s_11:SliceProp true s26_R s26_T (0x5050505050505050,3,[1,3,4],false):=mkSlice (w:=4) s26_B s6_B s6_L (by decide+kernel)
theorem s26_s_12:SliceProp true s26_R s26_T (0x3030303030303030,3,[0,3,4],false):=mkSlice (w:=4) s26_B s6_B s6_L (by decide+kernel)
theorem s26_s_13:SliceProp true s26_R s26_T (0x5555555555555555,7,[1,2,3,4],false):=mkSlice (w:=0) s26_B s13_B s13_L (by decide+kernel)
theorem s26_s_14:SliceProp true s26_R s26_T (0x3333333333333333,6,[0,3,2,4],false):=mkSlice (w:=0) s26_B s7_B s7_L (by decide+kernel)
theorem s26_s_15:SliceProp true s26_R s26_T (0x3333000033330000,3,[0,3,2],false):=mkSlice (w:=16) s26_B s6_B s6_L (by decide+kernel)
def s26_Z:List SliceD:=[(0x1100110011001100,3,[2,4],false),(0xf0f00000f0f0000,4,[0,1,3],false),(0x3300330033003300,4,[0,2,4],false),(0x505000005050000,3,[1,3],false),(0x555500005555,3,[2,1,3],false),(0xffff0000ffff,4,[0,2,1,3],false),(0x5500550055005500,4,[2,1,4],false),(0x5555000055550000,4,[1,2,3],false),(0xf000f000f000f00,3,[0,4,1],false),(0xf0f0f0f0f0f0f0f,6,[0,4,1,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0x5050505050505050,3,[1,3,4],false),(0x3030303030303030,3,[0,3,4],false),(0x5555555555555555,7,[1,2,3,4],false),(0x3333333333333333,6,[0,3,2,4],false),(0x3333000033330000,3,[0,3,2],false)]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=by
 intro s hs;simp only [s26_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s26_s_0
 · exact s26_s_1
 · exact s26_s_2
 · exact s26_s_3
 · exact s26_s_4
 · exact s26_s_5
 · exact s26_s_6
 · exact s26_s_7
 · exact s26_s_8
 · exact s26_s_9
 · exact s26_s_10
 · exact s26_s_11
 · exact s26_s_12
 · exact s26_s_13
 · exact s26_s_14
 · exact s26_s_15
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[(0,1,3)]),(10,[]),(11,[]),(12,[]),(13,[(0,2,3)]),(9,[]),(14,[]),(13,[(3,1,2)]),(15,[]),(13,[(1,0,1)]),(13,[(3,0,3)]),(9,[(0,1,3),(1,4,0)]),(13,[]),(13,[(2,2,3)]),(13,[(0,2,3),(1,4,1)]),(14,[(0,2,3)]),(13,[(3,1,2),(3,4,3)]),(9,[(0,2,3)]),(9,[(3,2,3)]),(9,[(0,2,3),(0,1,3)])]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,5,6,7,9,11,12,13,14,15,17,18,19,21,22,23,24,25],[0,4,8,10,16,20,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide+kernel)) (by decide+kernel)
def s26_PM:List Nat:=[2,4,8,32,64,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x2000000]
def s26_QM:List Nat:=[1,16,0x100,0x400,0x10000,0x100000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s26_C16:=toC16 s26_t.cuts
def s26_K16:=toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 29 29 0xfff 20 12 0x1000 (ofL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s26_PM s26_QM s26_C16 s26_K16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (65539,7) else (32,7)) else (bif bt v 6 then (29,7) else (3,7))) else (bif bt v 5 then (50,6) else (20,6))) else (bif bt v 4 then (bif bt v 5 then (17,6) else (14,6)) else (bif bt v 5 then (13,6) else (11,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (4,6) else (1,6)) else (12,5)) else (bif bt v 4 then (9,5) else (8,5)))) else (bif bt v 2 then (bif bt v 3 then (10,4) else (5,4)) else (65544,3))) else (bif bt v 1 then (bif bt v 2 then (65542,3) else (65537,3)) else (65541,2)))
def s26s:=Packed.states g_in5 g_bank 11
def s26h:=Packed.hints s26_code
def s26_d_3:=s26s 5 [0x2864cec4863ae23a52,0x23c6060bc400eb8da9,0x11e31265e200]
set_option maxHeartbeats 0 in
theorem s26_l_3:LevelN true s26_T 3 s26_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s26h 0 29 [0]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide+kernel)
def s26_x_3:=toC16 s26_d_3
set_option maxHeartbeats 0 in
theorem s26_n_3:5=s26_d_3.length:=rfl
def s26_d_4:=s26s 32 [0x32c936550ed2c36a69,0x632623a530ed1823a6,0x2d0c98da92c3b4ec49,0x74aa11e23a561d70b1,0xe99423c608e9982e44,0x38314608e98c2e4608,0xcd8e3e6c51f04793f9,0x64de1c875de169b247,0x7920d430b65e1a875c,0x1e48410c49d78692d9,0x6628218182f0c211e3,0x65a1d71812d0478c78,0x304d83aed09c3aed9,0x64d876630cc4cc11e3,0x41b0304cccb811e312,0x304cce]
set_option maxHeartbeats 0 in
theorem s26_l_4:LevelN true s26_T 4 s26_d_4:=levelStep_fast (nl:=5) (nx:=s26_x_3) (s26h 13 29 [0x1fa7e8f3c0be22d1]) s26_cfg s26_l_3 s26_n_3 rfl (by decide+kernel)
def s26_x_4:=toC16 s26_d_4
set_option maxHeartbeats 0 in
theorem s26_n_4:32=s26_d_4.length:=rfl
abbrev s26L5:=LevelN true s26_T 5
theorem s26g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s26_T 4 29 29 32 0xfff 0x1000 (ofL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s26_PM s26_QM s26_C16 s26_K16 s26_t.perms s26_x_4 Wp hs=true):s26L5 Wp:=levelStep_fast (nl:=32) (nx:=s26_x_4) hs s26_cfg s26_l_4 s26_n_4 rfl h
def s26d5_0:=s26s 40 [0x16223a750ed2c16279,0x532c7365d2c36a5d2c,0xa23a5b1b5785b11d78,0x460589ac3b46d4961d,0xb111d338c985896c3b,0xf8c11d238c11d2b8c0,0x423c2c4bc9363f3b11,0x1626e27f1f85c85897,0x26b0b9181626d08f18,0xfe4f6cd184f0c51816,0xf2c63e5d2c63a5d184,0x24f8f91647e1da1f64,0x7cd9e1f64f49f0fb27,0xef0478c373688fcccc,0xc1f3238c31d27b698f,0xe88ff33c3c91fe62e8,0x11f70b411e32e1]
set_option maxHeartbeats 0 in
theorem s26l5_0:s26L5 s26d5_0:=s26g5 (s26h 44 29 [0xeb462955df2a80eafa,0x2a0bb42b8685230447,0xdfbd44011483129887]) (by decide+kernel)
def s26d5_1:=s26s 40 [0x423f2d91f0478cb86a,0x3193785b0ed18f0d69,0xde17861c786b193785,0x518f0d611e31e1b823,0xb6abc2d8c783026b0c,0x6b2d9785a3af3192d,0xebc2cb6bbc2dbc1819,0x9285e16c63c4a335a4,0xc611ef0b411e31e1e,0x5e16423c63c350c792,0x30c7c9e182f241a430,0x75c64cbc1da11e30dc,0x263025b6d91f8eb8f8,0x628479782e423cbc3,0xc11e32419823c64837,0x27252847978ecc23cb,0x609342e464833847c8,96]
set_option maxHeartbeats 0 in
theorem s26l5_1:s26L5 s26d5_1:=s26g5 (s26h 44 45 [0x6a99f33eb66a6ba7cf,0x104579f7a1a9808040,0x3702f4423d404b1ee2,5]) (by decide+kernel)
def s26d5_2:=s26s 14 [0x308f186e0b908f186e,0x8f186e0c508f186e3b,0x626608f186626e4a50,0x6664e18db64f08f186,0x4e18dbe4f18dba4f18,0x25025d18dc24f185b2,0x18250320da18]
set_option maxHeartbeats 0 in
theorem s26l5_2:s26L5 s26d5_2:=s26g5 (s26h 11 57 [0x13f61fffb11848b2]) (by decide+kernel)
def s26_d_5:=(s26d5_0 ++ (s26d5_1 ++ s26d5_2))
theorem s26_l_5:s26L5 s26_d_5:=(LevelN_append s26l5_0 (LevelN_append s26l5_1 s26l5_2))
def s26_x_5:=toC16 s26_d_5
set_option maxHeartbeats 0 in
theorem s26_n_5:94=s26_d_5.length:=by decide+kernel
abbrev s26L6:=LevelN true s26_T 6
theorem s26g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s26_T 5 29 29 94 0xfff 0x1000 (ofL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s26_PM s26_QM s26_C16 s26_K16 s26_t.perms s26_x_5 Wp hs=true):s26L6 Wp:=levelStep_fast (nl:=94) (nx:=s26_x_5) hs s26_cfg s26_l_5 s26_n_5 rfl h
def s26d6_0:=s26s 40 [0x625b0b1785b2c1625d,0x88e8fc2c4474be1da1,0x6d47e16236a5f3191f,0xb1278c0b12f9cd8fc,0xe8fcb662e858c8278c,0x385f0ed2c5f39d1d9c,0xc7d45e1f62f0fb1f96,0xf21c2f876e42f9408f,0x7e3aa3fbc309f79e16,0xe17ee662d8f98fcc74,0x48278ccc4fccf0b799,0xc904b19709632e16f3,0xfccac5e47a2f23d1fd,0x11f8]
set_option maxHeartbeats 0 in
theorem s26l6_0:s26L6 s26d6_0:=s26g6 (s26h 110 29 [0x418d16c04aef91d11a,0x8e11d46f0a394b9b5d,0xccc259c0b2ab7eb52a,0xdd1aeefd518159a2da,0x36c323577aafceabe3,0xcae41d0f556eaec695,0x9a99214c43dd5baadd,0x1a0b]) (by decide+kernel)
def s26d6_1:=s26s 40 [0xc3b5e16c8347e3023f,0x78c784f18f0be71e16,0xe18c96c8fde16de482,0x196cebde16de0c096d,0x9631e16c835e16de25,0x8fde4825bc905b18f0,0x84f1931f8768c2798f,0x85f08f1f0478c2f0c3,0x7e18a30be1723f0b91,0x84e19208e32413c314,0x185024f0b9184f08f1,0xc63b183024f0c5184f,0x60c8278608f43047ed,0x1cbc826860c8268]
set_option maxHeartbeats 0 in
theorem s26l6_1:s26L6 s26d6_1:=s26g6 (s26h 180 70 [0x13d4a87d44fac696bb,0x6b4395d87d16346622,0x72b304b1d1f2068c1c,0x159c68e10702fba86f,0x90640e443ae229a03b,0x5f288eb15a8dba1c62,0x66671ac969b2778cc6,0xd9ec688b1f49f2a319,0x29d787324dda778dfd,0x10c29ac756355f64ac,0x9565da547bdca2284b,0xf5859433b12508a645,0x55f389af661ae3dc0a,0xa68772dd4e99edb519,0x3b96f]) (by decide+kernel)
def s26d6_2:=s26s 2 [0xb2c765963f]
set_option maxHeartbeats 0 in
theorem s26l6_2:s26L6 s26d6_2:=s26g6 (s26h 1 29 [5]) (by decide+kernel)
def s26_d_6:=(s26d6_0 ++ (s26d6_1 ++ s26d6_2))
theorem s26_l_6:s26L6 s26_d_6:=(LevelN_append s26l6_0 (LevelN_append s26l6_1 s26l6_2))
def s26_x_6:=toC16 s26_d_6
set_option maxHeartbeats 0 in
theorem s26_n_6:82=s26_d_6.length:=by decide+kernel
def s26_d_7:=s26s 17 [0xf787f907e587e1623f,0xede0fc86c7f7077987,0x178c1f9c1f8768fde0,0x3f902f903f0d71f8c,11]
set_option maxHeartbeats 0 in
theorem s26_l_7:LevelN true s26_T 7 s26_d_7:=levelStep_fast (nl:=82) (nx:=s26_x_6) (s26h 141 29 [0x48caeafa24e92bf0a8,0x2cab7479149896cb84,0x516fc5392e71935cc1,0x86cf22c32e8adc82e5,0x22706d7519b62da2da,0x9cb6d892d8ee2572ef,0x192e57964f33c7c57a,0x58a1ca32cca5ae33a2,0x6ef29cb104f42d90e3,0xc97a194609e3993e26,0x3046090ae59a7b58d1,0x13ae4be4396689a7b]) s26_cfg s26_l_6 s26_n_6 rfl (by decide+kernel)
def s26_x_7:=toC16 s26_d_7
set_option maxHeartbeats 0 in
theorem s26_n_7:17=s26_d_7.length:=rfl
def s26_d_8:=s26s 1 [31]
set_option maxHeartbeats 0 in
theorem s26_l_8:LevelN true s26_T 8 s26_d_8:=levelStep_fast (nl:=17) (nx:=s26_x_7) (s26h 12 29 [0x492493c25dc]) s26_cfg s26_l_7 s26_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 9 := lowSearch s26_B s26_l_8 (by decide +kernel)

def s27_T:Nat:=0x2ee02ee02ee02ee
def s27_R:List Nat:=[0,1,2,3]
def s27_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
def s27_Z:List SliceD:=[]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=fun _ h=>by cases h
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide)) (by decide+kernel)
def s27_PM:List Nat:=[2,4,8,32,64,0x80,0x200]
def s27_QM:List Nat:=[1,16,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s27_C16:=toC16 s27_t.cuts
def s27_K16:=toC16 (s27_t.kws.map mkKwM)
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s27_PM s27_QM s27_C16 s27_K16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (_:Nat):Nat×Nat:=(65536,65536)
def s27s:=Packed.states g_in4 g_bank 11
def s27h:=Packed.hints s27_code
def s27_d_3:=s27s 1 [15]
set_option maxHeartbeats 0 in
theorem s27_l_3:LevelN true s27_T 3 s27_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s27h 0 0 [0]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T:Nat:=0x8aba8aba8aba8aba
def s28_R:List Nat:=[0,1,2,3]
def s28_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
theorem s28_B:baseOK s28_T s28_R s28_E=true:=by decide+kernel
theorem s28_s_0:SliceProp true s28_R s28_T (0x3333333333333333,3,[0,2,3],false):=mkSlice (w:=0) s28_B s6_B s6_L (by decide+kernel)
def s28_Z:List SliceD:=[(0x3333333333333333,3,[0,2,3],false)]
theorem s28_Z_ok:∀ s ∈ s28_Z,SliceProp true s28_R s28_T s:=by
 intro s hs;simp only [s28_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s28_s_0
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[],[[]],[1,3,4,5,7,9,11,15],[0,2,6,8,10,12,13,14])
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide+kernel)) (by decide+kernel)
def s28_PM:List Nat:=[2,8,16,32,0x80,0x200,0x800,0x8000]
def s28_QM:List Nat:=[1,4,64,0x100,0x400,0x1000,0x2000,0x4000]
def s28_C16:=toC16 s28_t.cuts
def s28_K16:=toC16 (s28_t.kws.map mkKwM)
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s28_PM s28_QM s28_C16 s28_K16:=mkDagCfg s28_B s28_tp (by decide+kernel)
def s28_code (_:Nat):Nat×Nat:=(65536,65536)
def s28s:=Packed.states g_in4 g_bank 11
def s28h:=Packed.hints s28_code
def s28_d_3:=s28s 1 [15]
set_option maxHeartbeats 0 in
theorem s28_l_3:LevelN true s28_T 3 s28_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s28h 0 1 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T:Nat:=0x888ababa888ababa
def s29_R:List Nat:=[0,1,2,3,4]
def s29_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,17,25),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s29_B:baseOK s29_T s29_R s29_E=true:=by decide+kernel
theorem s29_s_0:SliceProp true s29_R s29_T (0x3333333333333333,4,[0,2,3,4],false):=mkSlice (w:=0) s29_B s27_B s27_L (by decide+kernel)
theorem s29_s_1:SliceProp true s29_R s29_T (0xff00ff00ff00ff00,4,[0,1,2,4],false):=mkSlice (w:=8) s29_B s17_B s17_L (by decide+kernel)
theorem s29_s_2:SliceProp true s29_R s29_T (0xff00ff00ff00ff,4,[0,1,2,4],false):=mkSlice (w:=0) s29_B s28_B s28_L (by decide+kernel)
def s29_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0xff00ff00ff00ff,4,[0,1,2,4],false)]
theorem s29_Z_ok:∀ s ∈ s29_Z,SliceProp true s29_R s29_T s:=by
 intro s hs;simp only [s29_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s29_s_0
 · exact s29_s_1
 · exact s29_s_2
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[],[[]],[1,3,4,5,7,9,11,12,13,15,17,19,23,27,31],[0,2,6,8,10,14,16,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s29_tp:TabsP true s29_R s29_T s29_t:=mkTabsP (cutsGood s29_Z_ok (by decide+kernel)) (by decide+kernel)
def s29_PM:List Nat:=[2,8,16,32,0x80,0x200,0x800,0x1000,0x2000,0x8000,0x20000,0x80000,0x800000,0x8000000,0x80000000]
def s29_QM:List Nat:=[1,4,64,0x100,0x400,0x4000,0x10000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s29_C16:=toC16 s29_t.cuts
def s29_K16:=toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg:DagCfg true s29_R s29_T s29_E s29_t 3 3 0x1ffff 15 17 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s29_PM s29_QM s29_C16 s29_K16:=mkDagCfg s29_B s29_tp (by decide+kernel)
def s29_code (_:Nat):Nat×Nat:=(65536,65536)
def s29s:=Packed.states g_in5 g_bank 11
def s29h:=Packed.hints s29_code
def s29_d_5:=s29s 1 [31]
set_option maxHeartbeats 0 in
theorem s29_l_5:LevelN true s29_T 5 s29_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s29h 0 3 [0]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T:Nat:=0x88f088f088f088f0
def s30_R:List Nat:=[0,1,2,3]
def s30_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s30_B:baseOK s30_T s30_R s30_E=true:=by decide+kernel
theorem s30_s_0:SliceProp true s30_R s30_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s30_B s12_B s12_L (by decide+kernel)
def s30_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s30_Z_ok:∀ s ∈ s30_Z,SliceProp true s30_R s30_T s:=by
 intro s hs;simp only [s30_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s30_s_0
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s30_t:Tabs:=(s30_C.map (mkCut true s30_Z),[],[[]],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
theorem s30_tp:TabsP true s30_R s30_T s30_t:=mkTabsP (cutsGood s30_Z_ok (by decide+kernel)) (by decide+kernel)
def s30_PM:List Nat:=[16,32,64,0x80,0x800,0x8000]
def s30_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s30_C16:=toC16 s30_t.cuts
def s30_K16:=toC16 (s30_t.kws.map mkKwM)
theorem s30_cfg:DagCfg true s30_R s30_T s30_E s30_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s30_PM s30_QM s30_C16 s30_K16:=mkDagCfg s30_B s30_tp (by decide+kernel)
def s30_code (_:Nat):Nat×Nat:=(65536,65536)
def s30s:=Packed.states g_in4 g_bank 11
def s30h:=Packed.hints s30_code
def s30_d_3:=s30s 1 [15]
set_option maxHeartbeats 0 in
theorem s30_l_3:LevelN true s30_T 3 s30_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s30h 0 1 [0]) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T:Nat:=0xa8a8afa0a8a8afa0
def s31_R:List Nat:=[0,1,2,3,4]
def s31_E:List (Nat×Nat×Nat):=[(0,4,5),(1,17,19),(2,1,5),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s31_B:baseOK s31_T s31_R s31_E=true:=by decide+kernel
theorem s31_s_0:SliceProp true s31_R s31_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false):=mkSlice (w:=0) s31_B s30_B s30_L (by decide+kernel)
theorem s31_s_1:SliceProp true s31_R s31_T (0xcccc0000cccc,3,[0,3,2],false):=mkSlice (w:=2) s31_B s12_B s12_L (by decide+kernel)
theorem s31_s_2:SliceProp true s31_R s31_T (0xaaaaaaaaaaaaaaaa,4,[2,1,3,4],false):=mkSlice (w:=1) s31_B s25_B s25_L (by decide+kernel)
def s31_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xcccc0000cccc,3,[0,3,2],false),(0xaaaaaaaaaaaaaaaa,4,[2,1,3,4],false)]
theorem s31_Z_ok:∀ s ∈ s31_Z,SliceProp true s31_R s31_T s:=by
 intro s hs;simp only [s31_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s31_s_0
 · exact s31_s_1
 · exact s31_s_2
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s31_t:Tabs:=(s31_C.map (mkCut true s31_Z),[],[[]],[5,7,8,9,10,11,13,15,19,21,23,27,29,31],[0,1,2,3,4,6,12,14,16,17,18,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s31_tp:TabsP true s31_R s31_T s31_t:=mkTabsP (cutsGood s31_Z_ok (by decide+kernel)) (by decide+kernel)
def s31_PM:List Nat:=[32,0x80,0x100,0x200,0x400,0x800,0x2000,0x8000,0x80000,0x200000,0x800000,0x8000000,0x20000000,0x80000000]
def s31_QM:List Nat:=[1,2,4,8,16,64,0x1000,0x4000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def s31_C16:=toC16 s31_t.cuts
def s31_K16:=toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg:DagCfg true s31_R s31_T s31_E s31_t 3 3 0x3ffff 14 18 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s31_PM s31_QM s31_C16 s31_K16:=mkDagCfg s31_B s31_tp (by decide+kernel)
def s31_code (_:Nat):Nat×Nat:=(65536,65536)
def s31s:=Packed.states g_in5 g_bank 11
def s31h:=Packed.hints s31_code
def s31_d_5:=s31s 1 [31]
set_option maxHeartbeats 0 in
theorem s31_l_5:LevelN true s31_T 5 s31_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s31h 0 3 [0]) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def s32_T:Nat:=0x1afa1afa1afa1afa
def s32_R:List Nat:=[0,1,2,3]
def s32_E:List (Nat×Nat×Nat):=[(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
theorem s32_B:baseOK s32_T s32_R s32_E=true:=by decide+kernel
theorem s32_s_0:SliceProp true s32_R s32_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s32_B s10_B s10_L (by decide+kernel)
def s32_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s32_Z_ok:∀ s ∈ s32_Z,SliceProp true s32_R s32_T s:=by
 intro s hs;simp only [s32_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s32_s_0
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s32_t:Tabs:=(s32_C.map (mkCut true s32_Z),[],[[]],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
theorem s32_tp:TabsP true s32_R s32_T s32_t:=mkTabsP (cutsGood s32_Z_ok (by decide+kernel)) (by decide+kernel)
def s32_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x800,0x1000]
def s32_QM:List Nat:=[1,4,0x100,0x400,0x2000,0x4000,0x8000]
def s32_C16:=toC16 s32_t.cuts
def s32_K16:=toC16 (s32_t.kws.map mkKwM)
theorem s32_cfg:DagCfg true s32_R s32_T s32_E s32_t 1 1 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s32_PM s32_QM s32_C16 s32_K16:=mkDagCfg s32_B s32_tp (by decide+kernel)
def s32_code (_:Nat):Nat×Nat:=(65536,65536)
def s32s:=Packed.states g_in4 g_bank 11
def s32h:=Packed.hints s32_code
def s32_d_4:=s32s 1 [15]
set_option maxHeartbeats 0 in
theorem s32_l_4:LevelN true s32_T 4 s32_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s32h 0 1 [0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T:Nat:=0x7aa07aa07aa07aa
def s33_R:List Nat:=[0,1,2,3]
def s33_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
theorem s33_B:baseOK s33_T s33_R s33_E=true:=by decide+kernel
theorem s33_s_0:SliceProp true s33_R s33_T (0xf0f0f0f0f0f0f0f,4,[0,3,1],false):=mkSlice (w:=0) s33_B s3_B s3_L (by decide+kernel)
def s33_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[0,3,1],false)]
theorem s33_Z_ok:∀ s ∈ s33_Z,SliceProp true s33_R s33_T s:=by
 intro s hs;simp only [s33_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s33_s_0
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s33_t:Tabs:=(s33_C.map (mkCut true s33_Z),[],[[]],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
theorem s33_tp:TabsP true s33_R s33_T s33_t:=mkTabsP (cutsGood s33_Z_ok (by decide+kernel)) (by decide+kernel)
def s33_PM:List Nat:=[2,8,32,0x80,0x100,0x200,0x400]
def s33_QM:List Nat:=[1,4,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def s33_C16:=toC16 s33_t.cuts
def s33_K16:=toC16 (s33_t.kws.map mkKwM)
theorem s33_cfg:DagCfg true s33_R s33_T s33_E s33_t 1 1 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s33_PM s33_QM s33_C16 s33_K16:=mkDagCfg s33_B s33_tp (by decide+kernel)
def s33_code (_:Nat):Nat×Nat:=(65536,65536)
def s33s:=Packed.states g_in4 g_bank 11
def s33h:=Packed.hints s33_code
def s33_d_4:=s33s 1 [15]
set_option maxHeartbeats 0 in
theorem s33_l_4:LevelN true s33_T 4 s33_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s33h 0 1 [0]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T:Nat:=0x788078807880788
def s34_R:List Nat:=[0,1,2,3]
def s34_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem s34_B:baseOK s34_T s34_R s34_E=true:=by decide+kernel
theorem s34_s_0:SliceProp true s34_R s34_T (0xf0f0f0f0f0f0f0f,4,[3,0,1],false):=mkSlice (w:=0) s34_B s1_B s1_L (by decide+kernel)
def s34_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[3,0,1],false)]
theorem s34_Z_ok:∀ s ∈ s34_Z,SliceProp true s34_R s34_T s:=by
 intro s hs;simp only [s34_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s34_s_0
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s34_t:Tabs:=(s34_C.map (mkCut true s34_Z),[],[[]],[3,7,8,9,10],[0,1,2,4,5,6,11,12,13,14,15])
theorem s34_tp:TabsP true s34_R s34_T s34_t:=mkTabsP (cutsGood s34_Z_ok (by decide+kernel)) (by decide+kernel)
def s34_PM:List Nat:=[8,0x80,0x100,0x200,0x400]
def s34_QM:List Nat:=[1,2,4,16,32,64,0x800,0x1000,0x2000,0x4000,0x8000]
def s34_C16:=toC16 s34_t.cuts
def s34_K16:=toC16 (s34_t.kws.map mkKwM)
theorem s34_cfg:DagCfg true s34_R s34_T s34_E s34_t 1 1 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s34_PM s34_QM s34_C16 s34_K16:=mkDagCfg s34_B s34_tp (by decide+kernel)
def s34_code (_:Nat):Nat×Nat:=(65536,65536)
def s34s:=Packed.states g_in4 g_bank 11
def s34h:=Packed.hints s34_code
def s34_d_4:=s34s 1 [15]
set_option maxHeartbeats 0 in
theorem s34_l_4:LevelN true s34_T 4 s34_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s34h 0 1 [0]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T:Nat:=0x7f007f007f007f0
def s35_R:List Nat:=[0,1,2,3]
def s35_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
theorem s35_B:baseOK s35_T s35_R s35_E=true:=by decide+kernel
theorem s35_s_0:SliceProp true s35_R s35_T (0xaaaaaaaaaaaaaaaa,4,[2,1,3],false):=mkSlice (w:=1) s35_B s10_B s10_L (by decide+kernel)
def s35_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[2,1,3],false)]
theorem s35_Z_ok:∀ s ∈ s35_Z,SliceProp true s35_R s35_T s:=by
 intro s hs;simp only [s35_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s35_s_0
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s35_t:Tabs:=(s35_C.map (mkCut true s35_Z),[],[[]],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
theorem s35_tp:TabsP true s35_R s35_T s35_t:=mkTabsP (cutsGood s35_Z_ok (by decide+kernel)) (by decide+kernel)
def s35_PM:List Nat:=[16,32,64,0x80,0x100,0x200,0x400]
def s35_QM:List Nat:=[1,2,4,8,0x800,0x1000,0x2000,0x4000,0x8000]
def s35_C16:=toC16 s35_t.cuts
def s35_K16:=toC16 (s35_t.kws.map mkKwM)
theorem s35_cfg:DagCfg true s35_R s35_T s35_E s35_t 1 1 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s35_PM s35_QM s35_C16 s35_K16:=mkDagCfg s35_B s35_tp (by decide+kernel)
def s35_code (_:Nat):Nat×Nat:=(65536,65536)
def s35s:=Packed.states g_in4 g_bank 11
def s35h:=Packed.hints s35_code
def s35_d_4:=s35s 1 [15]
set_option maxHeartbeats 0 in
theorem s35_l_4:LevelN true s35_T 4 s35_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s35h 0 1 [0]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 5 := lowSearch s35_B s35_l_4 (by decide +kernel)

def s36_T:Nat:=0x2eee2eee2eee2eee
def s36_R:List Nat:=[0,1,2,3]
def s36_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s36_B:baseOK s36_T s36_R s36_E=true:=by decide+kernel
theorem s36_s_0:SliceProp true s36_R s36_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s36_B s6_B s6_L (by decide+kernel)
def s36_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
theorem s36_Z_ok:∀ s ∈ s36_Z,SliceProp true s36_R s36_T s:=by
 intro s hs;simp only [s36_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s36_s_0
def s36_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s36_t:Tabs:=(s36_C.map (mkCut true s36_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
theorem s36_tp:TabsP true s36_R s36_T s36_t:=mkTabsP (cutsGood s36_Z_ok (by decide+kernel)) (by decide+kernel)
def s36_PM:List Nat:=[2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def s36_QM:List Nat:=[1,16,0x100,0x1000,0x4000,0x8000]
def s36_C16:=toC16 s36_t.cuts
def s36_K16:=toC16 (s36_t.kws.map mkKwM)
theorem s36_cfg:DagCfg true s36_R s36_T s36_E s36_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s36_PM s36_QM s36_C16 s36_K16:=mkDagCfg s36_B s36_tp (by decide+kernel)
def s36_code (_:Nat):Nat×Nat:=(65536,65536)
def s36s:=Packed.states g_in4 g_bank 11
def s36h:=Packed.hints s36_code
def s36_d_3:=s36s 1 [15]
set_option maxHeartbeats 0 in
theorem s36_l_3:LevelN true s36_T 3 s36_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s36h 0 1 [0]) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 4 := lowSearch s36_B s36_l_3 (by decide +kernel)

def stop_T:Nat:=0x57467766ffe40044
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,2,3),(1,0,2),(2,17,21),(3,2,10),(4,5,21),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem stop_s_0:SliceProp true stop_R stop_T (0xf000000000,3,[0,1],false):=mkSlice (w:=36) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1:SliceProp true stop_R stop_T (0x22000000220000,3,[2,5],false):=mkSlice (w:=17) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2:SliceProp true stop_R stop_T (0x2000200020002000,3,[4,5],false):=mkSlice (w:=13) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3:SliceProp true stop_R stop_T (0x2222222222222222,6,[3,5,4,2],false):=mkSlice (w:=1) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4:SliceProp true stop_R stop_T (0xaa000000aa0000,4,[2,1,5],false):=mkSlice (w:=17) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5:SliceProp true stop_R stop_T (0xff000000000000,4,[1,2,0],false):=mkSlice (w:=48) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6:SliceProp true stop_R stop_T (0x2200220022002200,4,[4,5,2],false):=mkSlice (w:=9) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7:SliceProp true stop_R stop_T (0x2222000022220000,4,[3,2,5],false):=mkSlice (w:=17) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8:SliceProp true stop_R stop_T (0x20002000200020,3,[4,5],false):=mkSlice (w:=5) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9:SliceProp true stop_R stop_T (0x22002200220022,4,[5,2,4],false):=mkSlice (w:=1) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10:SliceProp true stop_R stop_T (0xf000000000000,3,[0,1],false):=mkSlice (w:=48) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11:SliceProp true stop_R stop_T (0xaa00aa00aa00aa00,5,[4,2,1,5],false):=mkSlice (w:=9) stop_B s33_B s33_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12:SliceProp true stop_R stop_T (0x505000005050,3,[5,1,3],false):=mkSlice (w:=4) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13:SliceProp true stop_R stop_T (0xf0f000000000,4,[3,0,1],false):=mkSlice (w:=36) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14:SliceProp true stop_R stop_T (0xf0f00000f0f0,6,[5,3,1,0],false):=mkSlice (w:=4) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15:SliceProp true stop_R stop_T (0xff000000ff0000,7,[1,2,0,5],false):=mkSlice (w:=16) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16:SliceProp true stop_R stop_T (0xff0000,3,[2,1,0],false):=mkSlice (w:=16) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17:SliceProp true stop_R stop_T (0xffff000000000000,5,[3,1,2,0],false):=mkSlice (w:=48) stop_B s15_B s15_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18:SliceProp true stop_R stop_T (0xa000a000a000a000,4,[4,1,5],false):=mkSlice (w:=13) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19:SliceProp true stop_R stop_T (0xa000a000a000a0,4,[4,1,5],false):=mkSlice (w:=5) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20:SliceProp true stop_R stop_T (0xff00ff00000000,5,[2,4,1,0],false):=mkSlice (w:=32) stop_B s35_B s35_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21:SliceProp true stop_R stop_T (0xaaaa0000aaaa0000,5,[3,2,1,5],false):=mkSlice (w:=17) stop_B s15_B s15_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22:SliceProp true stop_R stop_T (0xc0c0c0c,3,[0,3,4],true):=mkSlice (w:=2) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23:SliceProp true stop_R stop_T (0xc000c000c000c00,3,[4,5,0],false):=mkSlice (w:=10) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24:SliceProp true stop_R stop_T (0xaa00aa00aa00aa,5,[2,4,1,5],false):=mkSlice (w:=1) stop_B s34_B s34_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25:SliceProp true stop_R stop_T (0xffffffff,6,[4,2,3,1,0],false):=mkSlice (w:=0) stop_B s31_B s31_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26:SliceProp true stop_R stop_T (0xf000f000f000f0,7,[1,4,0,5],false):=mkSlice (w:=4) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27:SliceProp true stop_R stop_T (0xcccccccccccccccc,6,[0,5,3,2,4],true):=mkSlice (w:=2) stop_B s29_B s29_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28:SliceProp true stop_R stop_T (0xf0f000000000000,4,[3,0,1],false):=mkSlice (w:=48) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29:SliceProp true stop_R stop_T (0xf000f000f000f000,5,[4,1,5,0],false):=mkSlice (w:=12) stop_B s32_B s32_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30:SliceProp true stop_R stop_T (0x50505050,3,[4,1,3],false):=mkSlice (w:=4) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31:SliceProp true stop_R stop_T (0x55555555,3,[4,1,3],false):=mkSlice (w:=0) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32:SliceProp true stop_R stop_T (0x505050505050505,4,[1,3,4,5],false):=mkSlice (w:=0) stop_B s16_B s16_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33:SliceProp true stop_R stop_T (0xf000f000000000,4,[1,4,0],false):=mkSlice (w:=36) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34:SliceProp true stop_R stop_T (0x5050505,3,[4,1,3],false):=mkSlice (w:=0) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35:SliceProp true stop_R stop_T (0x3000300030003000,4,[4,5,0],false):=mkSlice (w:=12) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36:SliceProp true stop_R stop_T (0xcccccccc,4,[0,3,2,4],true):=mkSlice (w:=2) stop_B s27_B s27_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37:SliceProp true stop_R stop_T (0x3333000000000000,3,[3,0,2],false):=mkSlice (w:=48) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38:SliceProp true stop_R stop_T (0xf0f00000f0f,6,[5,3,1,0],false):=mkSlice (w:=0) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39:SliceProp true stop_R stop_T (0xff00ff,4,[2,4,1,0],false):=mkSlice (w:=0) stop_B s30_B s30_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40:SliceProp true stop_R stop_T (0xf0f0f0f000000000,5,[3,1,4,0],false):=mkSlice (w:=36) stop_B s15_B s15_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41:SliceProp true stop_R stop_T (0xffff0000,4,[3,2,1,0],false):=mkSlice (w:=16) stop_B s25_B s25_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42:SliceProp true stop_R stop_T (0xf00000000,3,[0,1],false):=mkSlice (w:=32) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43:SliceProp true stop_R stop_T (0xf000f0,3,[4,1,0],false):=mkSlice (w:=4) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44:SliceProp true stop_R stop_T (0x3333000033330000,6,[3,0,2,5],false):=mkSlice (w:=16) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45:SliceProp true stop_R stop_T (0xa000a000a000a00,3,[4,5,1],false):=mkSlice (w:=9) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46:SliceProp true stop_R stop_T (0x3333333300000000,4,[3,0,2,4],false):=mkSlice (w:=32) stop_B s36_B s36_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47:SliceProp true stop_R stop_T (0xffff0000ffff0000,9,[3,1,2,0,5],false):=mkSlice (w:=16) stop_B s26_B s26_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48:SliceProp true stop_R stop_T (0xf0f0f0f,4,[4,3,1,0],false):=mkSlice (w:=0) stop_B s22_B s22_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49:SliceProp true stop_R stop_T (0xf0000000f00000,3,[1,0,5],false):=mkSlice (w:=20) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50:SliceProp true stop_R stop_T (0x3333333333333333,9,[3,0,5,4,2],false):=mkSlice (w:=0) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51:SliceProp true stop_R stop_T (0x3030303000000000,3,[3,0,4],false):=mkSlice (w:=36) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52:SliceProp true stop_R stop_T (0x30003000300030,4,[0,4,5],false):=mkSlice (w:=4) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53:SliceProp true stop_R stop_T (0x3030000030300000,3,[3,0,5],false):=mkSlice (w:=20) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54:SliceProp true stop_R stop_T (0xf0f00000000,4,[3,0,1],false):=mkSlice (w:=32) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55:SliceProp true stop_R stop_T (0xc000c000c000c000,3,[4,5,0],false):=mkSlice (w:=14) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_56:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,9,[4,3,5,1,0],false):=mkSlice (w:=0) stop_B s24_B s24_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_57:SliceProp true stop_R stop_T (0xf0f00000f0f0000,6,[3,5,1,0],false):=mkSlice (w:=16) stop_B s21_B s21_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_58:SliceProp true stop_R stop_T (0xa0a00000a0a0000,3,[3,5,1],false):=mkSlice (w:=17) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_59:SliceProp true stop_R stop_T (0xf0000000f,4,[5,1,0],false):=mkSlice (w:=0) stop_B s11_B s11_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_60:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,9,[3,4,1,5,0],false):=mkSlice (w:=4) stop_B s20_B s20_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_61:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a,4,[3,4,5,1],false):=mkSlice (w:=1) stop_B s23_B s23_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_62:SliceProp true stop_R stop_T (0xf0f00000f0f00000,4,[1,3,0,5],false):=mkSlice (w:=20) stop_B s19_B s19_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_63:SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c0,4,[0,5,3,4],true):=mkSlice (w:=6) stop_B s17_B s17_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_64:SliceProp true stop_R stop_T (0xf0f0f0f0,4,[4,1,0,3],false):=mkSlice (w:=4) stop_B s18_B s18_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_65:SliceProp true stop_R stop_T (0x3030303030303030,6,[3,0,4,5],false):=mkSlice (w:=4) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_66:SliceProp true stop_R stop_T (0x50500000505,3,[5,1,3],false):=mkSlice (w:=0) stop_B s12_B s12_L (by decide+kernel)
def stop_Z:List SliceD:=[(0xf000000000,3,[0,1],false),(0x22000000220000,3,[2,5],false),(0x2000200020002000,3,[4,5],false),(0x2222222222222222,6,[3,5,4,2],false),(0xaa000000aa0000,4,[2,1,5],false),(0xff000000000000,4,[1,2,0],false),(0x2200220022002200,4,[4,5,2],false),(0x2222000022220000,4,[3,2,5],false),(0x20002000200020,3,[4,5],false),(0x22002200220022,4,[5,2,4],false),(0xf000000000000,3,[0,1],false),(0xaa00aa00aa00aa00,5,[4,2,1,5],false),(0x505000005050,3,[5,1,3],false),(0xf0f000000000,4,[3,0,1],false),(0xf0f00000f0f0,6,[5,3,1,0],false),(0xff000000ff0000,7,[1,2,0,5],false),(0xff0000,3,[2,1,0],false),(0xffff000000000000,5,[3,1,2,0],false),(0xa000a000a000a000,4,[4,1,5],false),(0xa000a000a000a0,4,[4,1,5],false),(0xff00ff00000000,5,[2,4,1,0],false),(0xaaaa0000aaaa0000,5,[3,2,1,5],false),(0xc0c0c0c,3,[0,3,4],true),(0xc000c000c000c00,3,[4,5,0],false),(0xaa00aa00aa00aa,5,[2,4,1,5],false),(0xffffffff,6,[4,2,3,1,0],false),(0xf000f000f000f0,7,[1,4,0,5],false),(0xcccccccccccccccc,6,[0,5,3,2,4],true),(0xf0f000000000000,4,[3,0,1],false),(0xf000f000f000f000,5,[4,1,5,0],false),(0x50505050,3,[4,1,3],false),(0x55555555,3,[4,1,3],false),(0x505050505050505,4,[1,3,4,5],false),(0xf000f000000000,4,[1,4,0],false),(0x5050505,3,[4,1,3],false),(0x3000300030003000,4,[4,5,0],false),(0xcccccccc,4,[0,3,2,4],true),(0x3333000000000000,3,[3,0,2],false),(0xf0f00000f0f,6,[5,3,1,0],false),(0xff00ff,4,[2,4,1,0],false),(0xf0f0f0f000000000,5,[3,1,4,0],false),(0xffff0000,4,[3,2,1,0],false),(0xf00000000,3,[0,1],false),(0xf000f0,3,[4,1,0],false),(0x3333000033330000,6,[3,0,2,5],false),(0xa000a000a000a00,3,[4,5,1],false),(0x3333333300000000,4,[3,0,2,4],false),(0xffff0000ffff0000,9,[3,1,2,0,5],false),(0xf0f0f0f,4,[4,3,1,0],false),(0xf0000000f00000,3,[1,0,5],false),(0x3333333333333333,9,[3,0,5,4,2],false),(0x3030303000000000,3,[3,0,4],false),(0x30003000300030,4,[0,4,5],false),(0x3030000030300000,3,[3,0,5],false),(0xf0f00000000,4,[3,0,1],false),(0xc000c000c000c000,3,[4,5,0],false),(0xf0f0f0f0f0f0f0f,9,[4,3,5,1,0],false),(0xf0f00000f0f0000,6,[3,5,1,0],false),(0xa0a00000a0a0000,3,[3,5,1],false),(0xf0000000f,4,[5,1,0],false),(0xf0f0f0f0f0f0f0f0,9,[3,4,1,5,0],false),(0xa0a0a0a0a0a0a0a,4,[3,4,5,1],false),(0xf0f00000f0f00000,4,[1,3,0,5],false),(0xc0c0c0c0c0c0c0c0,4,[0,5,3,4],true),(0xf0f0f0f0,4,[4,1,0,3],false),(0x3030303030303030,6,[3,0,4,5],false),(0x50500000505,3,[5,1,3],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact stop_s_0
 · exact stop_s_1
 · exact stop_s_2
 · exact stop_s_3
 · exact stop_s_4
 · exact stop_s_5
 · exact stop_s_6
 · exact stop_s_7
 · exact stop_s_8
 · exact stop_s_9
 · exact stop_s_10
 · exact stop_s_11
 · exact stop_s_12
 · exact stop_s_13
 · exact stop_s_14
 · exact stop_s_15
 · exact stop_s_16
 · exact stop_s_17
 · exact stop_s_18
 · exact stop_s_19
 · exact stop_s_20
 · exact stop_s_21
 · exact stop_s_22
 · exact stop_s_23
 · exact stop_s_24
 · exact stop_s_25
 · exact stop_s_26
 · exact stop_s_27
 · exact stop_s_28
 · exact stop_s_29
 · exact stop_s_30
 · exact stop_s_31
 · exact stop_s_32
 · exact stop_s_33
 · exact stop_s_34
 · exact stop_s_35
 · exact stop_s_36
 · exact stop_s_37
 · exact stop_s_38
 · exact stop_s_39
 · exact stop_s_40
 · exact stop_s_41
 · exact stop_s_42
 · exact stop_s_43
 · exact stop_s_44
 · exact stop_s_45
 · exact stop_s_46
 · exact stop_s_47
 · exact stop_s_48
 · exact stop_s_49
 · exact stop_s_50
 · exact stop_s_51
 · exact stop_s_52
 · exact stop_s_53
 · exact stop_s_54
 · exact stop_s_55
 · exact stop_s_56
 · exact stop_s_57
 · exact stop_s_58
 · exact stop_s_59
 · exact stop_s_60
 · exact stop_s_61
 · exact stop_s_62
 · exact stop_s_63
 · exact stop_s_64
 · exact stop_s_65
 · exact stop_s_66
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[(0,2,3)]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(15,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[(0,2,3)]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(26,[]),(33,[]),(34,[]),(35,[]),(15,[(3,0,3)]),(36,[]),(37,[]),(38,[]),(26,[(3,0,3)]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(15,[(2,2,3)]),(15,[(3,1,2)]),(46,[]),(38,[(1,1,3)]),(47,[(0,3,4),(1,5,0)]),(48,[]),(49,[]),(38,[(1,2,3)]),(50,[(2,1,2)]),(51,[]),(15,[(0,1,2)]),(47,[(0,3,4)]),(26,[(2,2,3)]),(50,[(0,1,2)]),(52,[]),(53,[]),(50,[(1,0,2)]),(54,[]),(55,[]),(56,[(0,2,4),(1,5,1)]),(50,[(0,1,2),(1,5,0)]),(50,[(3,2,3)]),(50,[(0,1,2),(2,1,2)]),(50,[(0,2,3)]),(50,[(0,1,2),(3,5,0)]),(56,[(1,1,4),(0,5,2)]),(47,[(3,3,4)]),(57,[]),(47,[(2,3,4)]),(50,[(3,0,2)]),(50,[]),(14,[(1,2,3)]),(50,[(3,0,1)]),(47,[(3,1,4)]),(58,[]),(59,[]),(47,[(0,3,4),(1,5,1)]),(50,[(3,2,3),(3,5,1)]),(50,[(2,0,2)]),(47,[(2,3,4),(1,5,1)]),(60,[(0,3,4),(1,5,0)]),(56,[(3,2,4),(1,5,3)]),(50,[(0,3,4),(0,1,2)]),(50,[(2,3,4),(0,1,2)]),(60,[(3,3,4),(1,5,2)]),(50,[(0,3,4),(2,1,2)]),(47,[(1,3,4)]),(50,[(0,3,4),(3,2,3)]),(61,[]),(50,[(0,1,2),(0,5,3)]),(62,[]),(47,[(0,3,4),(2,3,4)]),(47,[]),(47,[(3,1,3),(0,5,4)]),(63,[]),(56,[(0,2,4),(1,1,4)]),(47,[(1,1,3),(0,5,4)]),(47,[(3,2,3),(0,3,4)]),(50,[(0,1,3)]),(50,[(0,0,2)]),(47,[(3,1,3)]),(47,[(3,1,4),(3,5,3)]),(50,[(2,1,2),(0,5,3)]),(56,[]),(47,[(1,1,3)]),(56,[(2,2,4)]),(50,[(0,3,4)]),(56,[(0,2,4)]),(56,[(3,2,4)]),(64,[]),(56,[(1,2,4)]),(56,[(2,2,3),(1,3,4)]),(50,[(2,3,4),(2,1,2)]),(47,[(2,3,2),(0,3,4),(1,6,0)]),(60,[(0,3,4),(1,5,2)]),(50,[(2,3,4)]),(47,[(1,1,4)]),(50,[(0,0,1)]),(50,[(0,3,4),(3,5,1)]),(56,[(1,3,4),(0,5,2)]),(50,[(3,2,3),(0,1,2)]),(56,[(3,1,4),(0,2,4)]),(60,[(1,3,4)]),(60,[(0,3,4)]),(60,[(2,3,4)]),(60,[(1,2,4),(0,5,3)]),(56,[(1,1,4)]),(47,[(0,2,3),(0,3,4)]),(47,[(3,2,3)]),(47,[(1,1,4),(0,5,3)]),(50,[(0,2,3),(3,5,1)]),(56,[(1,2,3),(0,5,4)]),(47,[(3,2,3),(3,1,4)]),(50,[(3,0,1),(0,1,2)]),(50,[(0,1,2),(3,5,3)]),(60,[(3,3,4)]),(14,[(1,1,3)]),(56,[(0,2,4),(3,5,1)]),(47,[(0,2,3)]),(50,[(0,1,4)]),(56,[(1,1,4),(2,5,2)]),(60,[(3,2,3)]),(56,[(3,1,4)]),(56,[(1,3,4)]),(47,[(0,3,4),(2,5,1)]),(56,[(1,1,3)]),(60,[(1,2,4)]),(50,[(0,0,3)]),(60,[(1,2,3)]),(60,[(3,2,3),(1,2,4)]),(56,[(1,1,2)]),(56,[(2,2,3)]),(50,[(2,0,2),(3,5,1)]),(60,[(3,2,3),(3,5,4)]),(56,[(1,2,3)]),(26,[(0,1,2)]),(15,[(3,1,2),(3,4,3)]),(47,[(1,1,3),(3,1,4)]),(60,[(3,2,3),(0,5,4)]),(56,[(0,2,4),(1,5,3)]),(60,[(1,2,3),(0,5,4)]),(60,[(3,2,4)]),(56,[(3,1,2)]),(50,[(0,0,2),(1,0,2)]),(50,[(0,1,4),(0,1,2)]),(50,[(2,1,4)]),(50,[(2,1,4),(3,5,3)]),(56,[(2,1,2),(3,5,4)]),(56,[(2,2,3),(3,5,4)]),(56,[(1,4,1),(2,0,2),(3,6,5)]),(47,[(2,3,1),(0,5,4),(1,6,0)]),(65,[]),(50,[(0,3,4),(1,0,2)]),(56,[(3,3,4)]),(56,[(2,2,3),(0,5,4)]),(47,[(0,3,2),(0,3,4),(1,6,0)]),(47,[(1,3,1),(0,5,4),(1,6,0)]),(47,[(2,3,4),(3,2,3)]),(47,[(3,1,4),(0,2,3)]),(60,[]),(56,[(2,0,2),(2,2,4)]),(56,[(2,0,2),(1,3,4)]),(50,[(0,3,4),(3,0,2)]),(56,[(2,0,2),(1,1,4)]),(47,[(3,1,4),(0,3,4)]),(50,[(2,3,4),(3,5,1)]),(56,[(1,4,1),(0,5,2),(3,6,0)]),(50,[(0,1,2),(1,5,0),(0,4,3)]),(56,[(2,2,3),(1,1,3)]),(50,[(0,4,3),(2,1,5),(2,3,2)]),(56,[(1,4,1),(0,5,2),(2,0,2)]),(56,[(2,0,2),(1,1,3)]),(56,[(0,0,1)]),(14,[(2,2,3)]),(50,[(0,3,4),(0,0,3)]),(56,[(2,0,2)]),(56,[(0,0,1),(1,1,4)]),(47,[(3,2,3),(0,5,4)]),(50,[(0,0,3),(1,5,2)]),(47,[(3,2,3),(1,1,4)]),(47,[(2,3,4),(0,3,4),(1,6,0)]),(50,[(3,0,3)]),(47,[(3,3,4),(1,5,2)]),(56,[(1,4,1),(0,5,2),(1,1,6)]),(47,[(3,1,4),(2,3,4)]),(47,[(0,3,4),(1,5,1),(1,5,0)]),(47,[(1,1,3),(2,5,2)]),(56,[(0,0,1),(1,5,2)]),(56,[(1,2,3),(2,5,4)]),(56,[(2,0,2),(3,3,4)]),(56,[(2,0,2),(3,1,4)]),(47,[(3,2,3),(2,5,1)]),(56,[(1,3,4),(2,5,1)]),(56,[(1,4,3),(0,5,2),(1,6,1)]),(56,[(1,4,1),(0,4,2),(0,1,0)]),(56,[(2,0,2),(2,2,3)]),(47,[(3,2,3),(2,5,4)]),(56,[(1,1,4),(0,5,0)]),(56,[(1,4,1),(0,1,0),(1,6,2)]),(47,[(3,2,3),(3,5,4)]),(14,[(1,1,3),(0,4,0)]),(56,[(2,0,2),(0,2,4)]),(56,[(1,4,1),(0,5,0),(0,5,2)]),(50,[(0,1,4),(3,5,3)]),(56,[(0,2,4),(0,0,1)]),(50,[(2,1,2),(3,5,3)]),(56,[(2,2,3),(1,5,1)]),(56,[(0,2,4),(3,5,0)]),(60,[(0,3,4),(1,0,4)]),(50,[(3,2,3),(0,1,4)]),(56,[(1,4,1),(0,5,2),(0,1,0)]),(47,[(0,3,4),(1,1,4)]),(47,[(2,3,2),(0,5,4),(1,6,0)]),(56,[(1,1,2),(0,5,4)]),(56,[(1,1,3),(1,1,2)]),(56,[(1,1,4),(1,1,2)]),(56,[(2,2,3),(3,5,0)]),(47,[(2,3,2),(2,3,4),(1,6,1)]),(56,[(3,1,2),(0,5,4)]),(47,[(3,2,3),(1,5,4)]),(56,[(1,3,4),(3,2,4)]),(56,[(3,3,4),(1,3,4)]),(56,[(2,2,3),(0,0,1)]),(50,[(0,2,3),(0,1,2)]),(56,[(0,1,4)]),(56,[(2,1,2),(1,5,4)]),(56,[(3,1,2),(2,5,3)]),(47,[(1,3,4),(2,5,2)]),(56,[(1,1,3),(0,5,0)]),(56,[(2,4,3),(0,5,2),(1,6,1)]),(56,[(2,1,2)]),(56,[(0,4,2),(1,5,1),(2,0,2)]),(47,[(1,1,3),(2,5,4)]),(56,[(0,4,2),(1,5,1),(3,5,0)]),(56,[(1,3,4),(0,0,1)]),(56,[(0,4,2),(1,5,1),(0,6,0)]),(56,[(1,4,1),(0,4,2),(0,1,0),(1,7,2)]),(47,[(3,2,3),(1,5,1)]),(26,[(3,1,2)]),(56,[(1,1,3),(2,5,4)]),(56,[(0,1,2)]),(56,[(1,1,3),(1,5,4)]),(56,[(0,4,2),(0,1,0),(1,5,6)]),(50,[(0,1,2),(1,5,0),(2,3,2)]),(56,[(2,1,3)]),(50,[(0,4,3),(2,1,5),(3,6,2)]),(56,[(0,0,1),(2,2,4)]),(50,[(2,3,2),(3,5,1),(1,6,0)]),(50,[(0,1,2),(1,5,0),(3,5,3)]),(56,[(2,2,4),(0,2,4)]),(56,[(3,3,4),(1,5,1)]),(56,[(3,3,2),(0,1,0),(1,5,6)]),(50,[(0,2,3),(2,1,4)]),(50,[(0,1,2),(0,4,3),(2,3,2)]),(56,[(0,4,2),(1,5,1),(0,1,0)]),(26,[(3,1,2),(3,4,3)]),(56,[(2,1,2),(1,5,3)]),(66,[]),(56,[(1,1,2),(2,5,3)]),(56,[(0,0,1),(3,3,4)]),(56,[(2,1,4)]),(50,[(3,2,3),(0,1,3)]),(56,[(0,2,4),(1,2,4)]),(50,[(0,0,3),(3,5,2)]),(50,[(0,1,4),(0,1,2),(1,6,0)]),(56,[(3,1,4),(1,5,3)]),(56,[(2,2,4),(3,5,0)]),(50,[(0,4,3),(0,0,3),(1,6,2)]),(56,[(0,4,2),(0,1,0),(1,6,2)]),(50,[(0,1,3),(0,1,2)]),(47,[(2,3,2),(2,5,4),(1,6,1)]),(50,[(2,0,2),(3,0,2)]),(50,[(3,2,3),(2,1,4)]),(56,[(3,1,4),(2,2,4)]),(56,[(2,2,4),(1,5,3)]),(60,[(1,4,0),(0,4,3),(0,5,1)]),(56,[(1,4,3),(3,3,2),(3,6,4)]),(47,[(0,3,4),(1,5,0),(1,1,6)]),(60,[(2,3,4),(1,5,1)]),(50,[(0,1,3),(0,5,4)]),(56,[(2,2,3),(1,5,4)]),(56,[(1,4,1),(0,1,0),(2,5,2)]),(56,[(1,1,4),(2,5,3)]),(47,[(0,3,4),(1,5,0),(2,3,6)]),(56,[(2,1,3),(1,5,4)]),(50,[(0,1,4),(3,5,3),(0,1,2)]),(50,[(0,0,2),(1,0,2),(3,5,6)]),(56,[(3,3,4),(3,5,2)]),(56,[(3,1,4),(3,5,0)]),(56,[(3,3,4),(1,1,3)]),(56,[(2,2,3),(2,5,4)]),(56,[(2,1,4),(1,5,3)]),(50,[(1,0,2),(0,5,3)]),(56,[(3,1,4),(3,5,2)]),(56,[(2,4,3),(1,5,1),(0,1,0)]),(56,[(1,1,3),(3,5,4)]),(56,[(3,2,4),(2,2,4)]),(47,[(2,3,4),(3,5,1)]),(56,[(1,1,3),(0,5,4)]),(56,[(0,4,2),(1,4,2),(3,5,6)]),(50,[(3,0,2),(3,2,3)]),(50,[(3,0,2),(3,5,3)]),(50,[(3,2,3),(0,2,3)]),(56,[(1,4,1),(0,4,2),(1,6,1)]),(50,[(0,1,2),(3,4,3),(3,6,1)]),(56,[(2,2,4),(1,1,4)]),(56,[(1,3,1),(3,4,5),(2,0,2)]),(60,[(1,4,0),(2,5,3),(1,6,2)]),(50,[(0,1,4),(2,3,2),(3,6,1)]),(56,[(3,1,4),(1,1,4)]),(47,[(2,3,4),(1,5,1),(2,3,6)]),(56,[(2,2,4),(1,5,1)]),(50,[(0,1,2),(3,5,1),(1,5,0)]),(56,[(1,4,3),(1,5,1),(0,6,2)]),(50,[(3,0,1),(0,1,4)]),(50,[(2,1,4),(3,5,3),(0,6,2)]),(56,[(1,4,1),(0,5,2),(0,1,0),(1,6,7)]),(50,[(3,2,3),(1,5,0)]),(56,[(1,1,3),(0,5,2)]),(56,[(3,4,2),(2,0,2),(1,6,5)]),(56,[(1,1,2),(2,5,4)]),(50,[(0,4,3),(2,3,2),(3,6,1)]),(56,[(1,4,3),(0,5,2),(0,1,0)]),(60,[(1,0,4),(0,5,3)]),(50,[(0,1,2),(1,5,0),(0,3,2)]),(56,[(1,2,4),(2,5,3)]),(50,[(0,1,2),(3,5,3),(0,4,3)]),(47,[(0,3,4),(2,5,1),(1,6,0)]),(56,[(2,1,3),(3,5,4)]),(56,[(1,4,3),(2,5,1),(2,0,2)]),(56,[(1,3,1),(3,4,5),(3,3,2)]),(47,[(0,3,4),(1,5,0),(1,1,4)]),(56,[(1,4,3),(0,1,0),(1,6,2)]),(56,[(1,4,1),(0,1,0),(3,6,5)]),(56,[(3,1,2),(2,5,4)]),(47,[(2,3,2),(3,5,4),(1,1,6)]),(50,[(0,1,3),(0,1,2),(1,6,0)]),(56,[(2,4,3),(1,5,1),(2,0,2)]),(56,[(1,3,1),(3,3,2),(3,6,4)]),(50,[(0,1,2),(1,5,0),(0,5,3)]),(50,[(0,2,3),(0,1,4)]),(50,[(0,4,3),(1,0,2),(0,3,6)]),(47,[(2,3,2),(2,5,1),(3,6,4)]),(60,[(3,2,3),(1,0,4)]),(60,[(1,4,0),(2,4,3),(1,6,2)]),(56,[(0,4,2),(1,5,1),(2,0,2),(3,7,6)]),(47,[(2,3,4),(1,5,1),(2,3,6),(1,7,0)]),(50,[(0,1,4),(0,1,2),(3,6,0)]),(47,[(0,3,4),(2,5,1),(3,6,3)]),(60,[(1,0,4),(2,5,3)]),(56,[(1,1,4),(2,5,0)]),(50,[(0,1,2),(3,5,1),(3,5,0)]),(60,[(1,4,0),(0,4,3),(1,6,2)]),(60,[(1,4,0),(0,4,3),(2,5,3)]),(56,[(1,4,1),(2,5,0),(0,5,2)]),(47,[(2,3,4),(0,2,3)]),(60,[(3,3,4),(1,0,4)]),(56,[(2,4,3),(0,1,0),(1,6,2)]),(60,[(1,0,4)]),(56,[(1,4,1),(0,4,2),(0,1,0),(3,7,5)]),(56,[(0,2,4),(2,3,4)]),(50,[(0,1,4),(0,1,2),(3,6,0),(1,7,5)]),(47,[(0,3,4),(3,5,3),(1,6,1)]),(56,[(3,2,4),(3,5,3)]),(47,[(2,3,2),(1,5,4),(3,1,6)]),(56,[(1,1,4),(0,3,4)]),(57,[(0,1,3)]),(56,[(1,4,3),(0,5,2),(0,1,0),(1,6,7)]),(47,[(3,1,4),(2,3,2),(1,6,1)]),(60,[(3,1,4)]),(60,[(1,4,0),(1,2,3),(0,4,6)]),(60,[(1,4,0),(0,4,3),(3,1,5)]),(60,[(1,0,4),(1,2,3)]),(50,[(0,4,3),(3,0,2),(3,6,3)]),(50,[(2,1,4),(3,5,3),(2,3,2)]),(50,[(0,4,3),(2,3,2),(1,6,0)]),(50,[(0,4,3),(2,3,2),(3,6,1),(1,7,0)]),(60,[(1,0,4),(2,5,1)]),(56,[(1,3,4),(0,3,4)]),(60,[(3,3,4),(1,5,0)]),(60,[(1,4,0),(0,5,3),(2,5,3)]),(60,[(2,3,4),(1,0,4)]),(50,[(0,1,2),(1,5,0),(3,5,3),(0,4,3)]),(60,[(1,4,0),(0,4,3),(3,1,5),(2,7,3),(3,8,5)]),(56,[(1,1,4),(0,1,4)]),(50,[(0,1,2),(1,5,0),(0,4,3),(2,3,2)]),(60,[(1,0,4),(0,5,1)]),(56,[(3,2,4),(2,3,4)]),(60,[(3,2,4),(1,5,0)]),(56,[(2,4,3),(1,5,1),(0,6,2)]),(60,[(1,4,0),(3,1,5),(2,6,3)]),(47,[(2,3,2),(0,3,4),(3,6,3)]),(60,[(3,1,4),(1,5,0)]),(56,[(1,4,3),(2,4,2),(3,6,5)]),(56,[(1,4,3),(0,5,2),(0,1,0),(1,7,2)]),(60,[(3,1,4),(3,5,3)]),(47,[(0,3,4),(3,5,3),(1,5,1)]),(60,[(1,4,0),(3,1,5),(0,6,3)]),(56,[(2,4,3),(1,5,1),(0,1,0),(1,7,2)]),(60,[(1,2,4),(2,5,1)]),(60,[(3,1,4),(1,5,2)]),(60,[(1,4,0),(0,4,3),(3,1,5),(0,7,3)]),(50,[(0,1,4),(0,1,2),(3,6,3)]),(56,[(1,1,3),(0,3,4)]),(56,[(2,0,2),(2,3,4)]),(60,[(1,4,0),(0,4,3),(3,1,5),(2,7,3)]),(56,[(1,4,1),(0,1,0),(1,6,2),(0,5,2)]),(50,[(0,1,4),(0,1,2),(2,3,2)]),(56,[(0,3,4)]),(60,[(1,1,2),(3,5,4)]),(60,[(3,1,3),(0,5,4)]),(50,[(0,1,4),(0,1,2),(1,6,0),(2,3,2)]),(50,[(0,1,4),(0,1,2),(1,6,0),(3,6,3)]),(60,[(3,1,4),(1,0,4)]),(47,[(2,3,2),(2,5,1),(1,5,4)]),(56,[(3,1,4),(2,1,4)]),(56,[(0,0,1),(0,3,4)]),(47,[(0,3,4),(3,5,3),(1,6,1),(2,3,2)]),(50,[(0,4,3),(2,1,5),(3,6,2),(3,7,3)]),(56,[(0,0,1),(2,1,4)]),(56,[(1,1,2),(0,3,4)]),(50,[(0,1,4),(2,3,2),(3,6,1),(1,7,0)]),(50,[(0,4,3),(3,0,2),(2,3,2)]),(56,[(2,0,2),(0,3,4)]),(50,[(0,1,3),(0,1,2),(2,3,2)]),(56,[(2,3,4)]),(50,[(0,1,3),(0,1,2),(1,6,0),(3,6,3)]),(56,[(2,4,3),(1,5,1),(2,0,2),(3,7,6)]),(50,[(0,1,3),(0,1,2),(1,6,0),(2,3,2)]),(56,[(2,2,4),(1,5,0)]),(50,[(0,1,3),(0,1,2),(3,6,3)]),(50,[(3,0,2),(0,2,3)]),(56,[(2,2,4),(0,3,4)]),(56,[(3,3,4),(2,3,4)]),(38,[(1,1,3),(0,4,0)]),(56,[(3,1,4),(0,3,4)])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[],[[]],[2,6,18,21,22,23,24,25,26,27,28,29,30,31,33,34,37,38,40,41,42,44,45,46,49,50,54,56,57,58,60,62],[0,1,3,4,5,7,8,9,10,11,12,13,14,15,16,17,19,20,32,35,36,39,43,47,48,51,52,53,55,59,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[4,64,0x40000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x200000000,0x400000000,0x2000000000,0x4000000000,0x10000000000,0x20000000000,0x40000000000,0x100000000000,0x200000000000,0x400000000000,0x2000000000000,0x4000000000000,0x40000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x1000000000000000,0x4000000000000000]
def stop_QM:List Nat:=[1,2,8,16,32,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x80000,0x100000,0x100000000,0x800000000,0x1000000000,0x8000000000,0x80000000000,0x800000000000,0x1000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x80000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000]
def stop_C16:=toC16 stop_t.cuts
def stop_K16:=toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 466 466 0xffffffff 32 32 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (65540,12) else (65538,12)) else (65539,11)) else (181,10)) else (bif bt v 9 then (121,10) else (104,10))) else (bif bt v 8 then (bif bt v 9 then (100,10) else (98,10)) else (bif bt v 9 then (94,10) else (93,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (92,10) else (91,10)) else (bif bt v 9 then (90,10) else (87,10))) else (bif bt v 8 then (bif bt v 9 then (86,10) else (82,10)) else (bif bt v 9 then (81,10) else (80,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (79,10) else (78,10)) else (bif bt v 9 then (77,10) else (76,10))) else (bif bt v 8 then (bif bt v 9 then (75,10) else (74,10)) else (bif bt v 9 then (72,10) else (68,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (66,10) else (62,10)) else (bif bt v 9 then (60,10) else (59,10))) else (bif bt v 8 then (bif bt v 9 then (44,10) else (30,10)) else (bif bt v 9 then (25,10) else (18,10)))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (113,9) else (70,9)) else (bif bt v 8 then (67,9) else (65,9))) else (bif bt v 7 then (bif bt v 8 then (63,9) else (61,9)) else (bif bt v 8 then (57,9) else (56,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (53,9) else (51,9)) else (bif bt v 8 then (50,9) else (49,9))) else (bif bt v 7 then (bif bt v 8 then (47,9) else (21,9)) else (69,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (58,8) else (55,8)) else (bif bt v 7 then (54,8) else (52,8))) else (bif bt v 6 then (bif bt v 7 then (48,8) else (46,8)) else (bif bt v 7 then (43,8) else (42,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (40,8) else (38,8)) else (bif bt v 7 then (36,8) else (20,8))) else (bif bt v 6 then (bif bt v 7 then (19,8) else (13,8)) else (bif bt v 7 then (9,8) else (7,8)))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (6,8) else (5,8)) else (bif bt v 7 then (4,8) else (2,8))) else (bif bt v 6 then (45,7) else (41,7))) else (bif bt v 5 then (bif bt v 6 then (39,7) else (34,7)) else (bif bt v 6 then (32,7) else (31,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (29,7) else (17,7)) else (bif bt v 6 then (11,7) else (8,7))) else (bif bt v 5 then (bif bt v 6 then (1,7) else (0,7)) else (33,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (28,6) else (27,6)) else (bif bt v 5 then (26,6) else (24,6))) else (bif bt v 4 then (bif bt v 5 then (23,6) else (22,6)) else (bif bt v 5 then (16,6) else (15,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (14,6) else (12,6)) else (bif bt v 5 then (10,6) else (3,6))) else (bif bt v 4 then (65544,5) else (65541,5))))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65542,4) else (65537,4)) else (65543,3)) else (65536,2)))
def stops:=Packed.states g_in6 g_bank 11
def stoph:=Packed.hints stop_code
def stop_d_4:=stops 15 [0x1818649666f30cd502,0x102085160182045160,0x47c03044812538c00c,0xa2d82230ca2d80e30c,0xa549c4406146b0408,0x40892c216d8040820a,0x28a08040892c2004ab,0x30c2003b54ab408237,0x8010232e714008121f]
set_option maxHeartbeats 0 in
theorem stop_l_4:LevelN true stop_T 4 stop_d_4:=levelStep_fast (nl:=0) (nx:=[]) (stoph 4 466 [0x34e69ccb4e]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide+kernel)
def stop_x_4:=toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4:15=stop_d_4.length:=rfl
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 466 466 15 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nl:=15) (nx:=stop_x_4) hs stop_cfg stop_l_4 stop_n_4 rfl h
def stopd5_0:=stops 40 [0xbba5697267212620f8,0xe040ce31c728f406c8,0x84af84796c7028e3d8,0x30435033379866a716,0x255b738c497249666f,0x89c5a026451c6132dd,0x520610cec01c410014,0xc31070116818620e0,0x8a3dbac9b0c41c504,0x20d4181c6336101004,0x961980a38c30024891,0x1801808aa0741808a9,0x11f60518c00c067503,0x80940050b146008914,0xc1223b70015a7a400,0x22419a006091040bd0,0xa1046ed60790600c11,0x1808aa14106006022a,0x675424a700c0da680,0x41047c03048820c00c,0x2006081400801824,0xc00c11205]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 14 466 [0xc0145cc979a5b00656,0xa3e4fc]) (by decide+kernel)
def stopd5_1:=stops 40 [0xe0802250bc0400c122,0x70840400885020823,0x20631808a8e40c6186,0x4050c22d030c4050c5,0x12248e33412248e30c,0x22a890308516c0e3d0,0x54cb6022a242658c60,0xa203180cea06122c04,0x122c0674cb2051ac0d,0x20c0e3801067d8244,0x31456051c01456071c,0x114520c0c314520c0e,0x63233044808c8cc0e,0x38fc1060719a20c052,0x38c33008b38cd048b0,0x30c4180a40c805eb0,0x900bd60618620c022d,0xc4b16071e80916071,0x8cbb014750c1976071,0xe128b60518c5b01471,0x1450488c318966c0]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 12 470 [0x645e0135802df78c31,0x82c1]) (by decide+kernel)
def stopd5_2:=stops 40 [0x4442818a290048903,0x40c31004242818a290,0x8ddf1911aba0244122,0x57c485038d48685122,0xe32db14150c9210c40,0x251862dd2471c00c48,0x488504a4d91c6282de,0xa54b238c216d8a080,0x8112596d8064818a,0x1410076a8112584141,0xb92149404d98146484,0x7a718c18409238cb0c,0x9700204374e3081186,0x55926f32ac374516f9,0x7ce38067e48e36f524,0x9c50087c9196102308,0x4008113338c20460cb,0x32e48ea0811971475,0x8919c700204334e38,0x6a71b7b8409238e004,0x97002052dce3801029,0xe00c59238c584a4c51,0x1dc8a22]
set_option maxHeartbeats 0 in
theorem stopl5_2:stopL5 stopd5_2:=stopg5 (stoph 19 474 [0x2c402cb20110c5964d,0x190088402cc8063]) (by decide+kernel)
def stop_d_5:=(stopd5_0 ++ (stopd5_1 ++ stopd5_2))
theorem stop_l_5:stopL5 stop_d_5:=(LevelN_append stopl5_0 (LevelN_append stopl5_1 stopl5_2))
def stop_x_5:=toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5:120=stop_d_5.length:=by decide+kernel
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 466 466 120 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nl:=120) (nx:=stop_x_5) hs stop_cfg stop_l_5 stop_n_5 rfl h
def stopd6_0:=stops 40 [0x541267c20541262138,0x541127c14546727c20,0x6141479ec282067994,0xbb84032e9c4c6f92cf,0x7080f91c7177407c8b,0x5421387080eecf928f,0xa084a4ef5c203e5c20,0x4c3cdc201029297083,0xe260819d7b1c167b1c,0xe261709b638ee261b6,0xb70812e4f9713051d6,0x9e3cdc08b956e12b4b,0xbe1175b0f0a3cf6081,0xa8224fcd08211e4c92,0x95618264b30c60b500,0x1c3e410e4983e6804c,0x991c7ca5d982f4724c,0xbd301325cec305a980,0xe48b197a22e60]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 26 466 [0xf64032f8bbbbb32d96,0x110cbcc3cc02218bf,0x1ad3ea01215306]) (by decide+kernel)
def stopd6_1:=stops 40 [0xd61322871d61cbb0b7,0xc0241d152500872451,0xa0840448a4a507a547,0x90084a445c40529b,0x4d451e7b04d440cf38,0x24d1172af6126967b0,0x51c51e7b040c51cf3,0xc59410a32d2f45157b,0xb2824bf32f60b28234,0x2ec11229294c104558,0xb063440ce7d849e5b8,0xaf604c967b063451cf,0x494b5d948b61030992,0x10819c7b260559abb0,0x7b02acb5d83011c7b0,0x51c7b130c11c7b0916,0x69c698b30cd4f2d808,0x9865a63822accde608,0x6fb245d9a08a2ae002]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 35 472 [0x5dc1fff577770cd675,0x49f4f2eaeeefaf5779,0x4985e016a796527cb9,0x14ec7a596672c]) (by decide+kernel)
def stopd6_2:=stops 40 [0x54dfa48bb4031248f9,0x683b121494a0844852,0x45c26451d622e4851d,0x3299228eb6ff0992ec,0x3121325cb8084c9661,0xeb801325584cb81956,0xc957e0264ab3413228,0x8eb099705147586784,0x522ce13228eb841322,0x402402923800900fca,0x8e3d09965bb838a2af,0x42923c408b38020a0,0x1465f810504719a105,0x28a8f84cd045597182,0x1021b938f114547928,0xc1678a916d8860238f,0x78933c11c788916789,0xb1c6e12d8b3c40851c,0x268822adc2c5a5]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 33 474 [0x597b4bf7f43d21e836,0xbdb4a130e00b6ba8bf,0x72bff66566db21b32b,0x19643a7b]) (by decide+kernel)
def stopd6_3:=stops 40 [0xa38dc3451569a628ab,0x24494049883e4d0c10,0x3ca0040051120c00a2,0x46598429128c2001a3,0x205052264068c93203,0xa2a3e0310281168986,0xa0121e41a9143c839c,0x434aa0b30c60a1e234,0xf96634ad8b30c5151e,0xa5044c3092943c4a1d,0xab2878862950f20c40,0xdd2879862833279060,0xa5a400f233b0055862,0x1e09e234a24a00f11,0xd8038ccec03238c694,0xd31a500e1e718d299,0xc69403899a634ae220,0x83c71182878802912a,0x52ccb0d1883c4b26a8,0x142e]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 31 477 [0x3cf634963d2cd3db77,0xb8619dbbd6e65dddc0,0xfa402c8049936cdccb,0x1910bf]) (by decide+kernel)
def stopd6_4:=stops 40 [0x82adc54415678650b3,0x670013271784599488,0x88383cc2380873c820,0x71920e0db20e051961,0x58620e0d320e1c6cdb,0xe3091705590701166,0x4503ac338507986711,0xa041f22eee141f2e1,0x4c338a071b85028eb7,0x30c2eee0f30c41c004,0x71860bd7071867020f,0x7006db871d2ec33814,0x8cb976e1c7cbb1c717,0xa3c9b2952c2ee788e3,0x20f32da9c084c471c,0x6e46e0b370e425de27,0xe3d0e211d6e03a611d,0x489388439671e87108,0x1801e4]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 26 479 [0x59654cb3cf00b005a9,0x26fd0bff6482eb2c80,0xeee5b2cb3]) (by decide+kernel)
def stopd6_5:=stops 40 [0x81e08b44c3103c2913,0x10a079130c60f1e218,0x2c460f1e21aa1e3c83,0xcd84006b0412704012,0x6202c64e8cd8404718,0x818c004d200401110,0xc4465a8430002b534,0x8180124c8206054123,0x1810044898600c0f30,0xc300446b068c01122a,0x911a619a0238c3302c,0x15f38c2060429230c0,0xa1a3223543462d4334,0x84014092544460161a,0x124ca8302ac0506075,0x2446d340048ea34100,0x454db080090a4a801,0xc0e300c0674db00c,0x208f8238c03014758c,0]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 38 479 [0xd35d6b7fe0f181b2d1,0x8c83c803ca320f216c,0xa83cc5b0798e7d20f2,0x380f28bfb20f380f21,0x1e810140f480f400f,0x1ea19079807a8641e9,0]) (by decide+kernel)
def stopd6_6:=stops 40 [0x1010040e004040123,0x18036448e3401e8ea8,0x65001122c1940a49ed,0x4a002c4a0032448b0,0x8891a04a002246820c,0x891c80114004594003,0xc01f98802235944600,0xac103111804d088ced,0xc1420112241880a49,0xbf4489040c2860132,0x4012208180304c8300,0x20819a0200b1040bd0,0x40112241030200895,0x57c02c41801c448906,0x20c19a004483040cd0,0x26818d14b60c0052d1,0x81a30044aa040d180,0xd18022450346008916,0x15a9a062970089140,0x224100506095042230,0x400c05e53280102840,0x19d4682006022a8d0,0x1003]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 32 491 [0xcb46969442018ba702,0xd885edec022115ec82,0xdb32f0731ccb1cc34b,0x8c65d]) (by decide+kernel)
def stopd6_7:=stops 40 [0x4100304c820c00c122,0xa8030446d3400c0ea3,0x411f040122080180a4,0x10048820200532910,0x2250a004040102801,0x1d5e02020091041808,0x60823e01122cd07640,0x66800a64e60800884d,0x8a6c02235a00468010,0x48c002b5343453472d,0x51238123000ad44aa0,0x305a843148f48c0068,0xcc1ea376602b4f54d7,0x722a3766161aa186e,0x4612130c0b9309b2b,0x60e1b24011836420c,0x9030b0d50860f14f52,0x6c39431035c310306a,0x2063180e38d808a8e3,0x45002024c914008087,0x78080932]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 51 498 [0xf003ee03ec03ea360e,0x218502cc83f403f203,0xc37703f63a0fb0c83f,0x8253a532e107dc941f,0xe407ec07f007f0741f,0xfc1ec1fb0507e87b07,0xa0fe80fe901809d281,0x3fc03fa6fe683fc53e,0x3ae8]) (by decide+kernel)
def stopd6_8:=stops 40 [0x6b863038c20c055922,0x639a1881ae3f63011c,0xab049b65584d408524,0x860719005d0cbe8c0,0x1060c11c62180a3ac6,0xa11489c008084246,0x33cc3100a108b44c31,0x336c80a18a32c31014,0x32028622a6db929014,0x4050c22ccb0c4050cd,0x100bf14898488a1956,0xa236c3100bf08b44c3,0x922ec20c4923e49066,0x43923ca0042471b93,0x80848e3341090a48c2,0x961881234c8121465f,0x911971891724090459,0x4424265c62488d9242,0x24851d612112149512,0x244915612]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 28 511 [0x6777794d94d979f6cd,0x32f9b20110f3c02c01,0x85bffe5b2ccb]) (by decide+kernel)
def stopd6_9:=stops 40 [0x68c05e4e334908c0f3,0x6022a9184602f22923,0xaa236da301153ac20c,0xea4611808a8a42d808,0xb20c0674db083180c,0x8e0046071846028675,0x88e320318186406303,0x9a3038c63044618c60,0xd04602923344181e66,0x3cd8090957e023038c,0x59564180459d618830,0xc051964180a3ad804,0x9060116658620c0d32,0x2236580a4465c6605c,0xc05254c11090997198,0x16055848b014758484,0x76028eb1878ec0e309,0x3181e49c6962c0bb3c,0x62d8166c0f2451d6]
set_option maxHeartbeats 0 in
theorem stopl6_9:stopL6 stopd6_9:=stopg6 (stoph 107 497 [0x46e080ce7b3cfe7b4b,0x5020537f608104093,0x6a2682060205020402,0x204610380fa881a9fc,0xa47041225682070d08,0x105810500fc00fb93f,0x8081c3503410681060,0x103881a082c0834083,0x8100840dfcbc41078,0x203f2040817881f90d,0x2140213021239e6842,0x4084ce783f46842120,0x854085c08580854081,0xb9bfa1a821234297a0,0x1a5e90d410c810c010,0x8140844dfc21002181,0xa010d010481031cf0,0xe0684366fe6f379a1,0xff8fbf843a6fe10d81,0x43c6]) (by decide+kernel)
def stopd6_10:=stops 40 [0x6022a28eb18c0454e3,0x4dd18c0e36022a28cb,0xd38d2cd8172e52c0ab,0xb2ad80a19d32c63019,0x14758c3cb6071b072,0xf1475b96b014759e5b,0x980a3ae1301475b072,0x10cfa461011109c7d,0x969140080867d22801,0x7002021f948e004046,0x2100481c00840124,0x41450491c008091207,0x480248c20a28238e00,0x48190180912061051,0x41083014648420a290,0x91110a06106028c89,0x26e9178080821d2208,0x19a084010a50fc0404,0x8401045a87e0210049,0x91207e021004819a0,0x488248fc060471f808,0x6820]
set_option maxHeartbeats 0 in
theorem stopl6_10:stopL6 stopd6_10:=stopg6 (stoph 77 543 [0xd21e6fc8cd6179bf7f,0xb1a693cddfdcb42172,0xfdfdbf23009bd405bf,0xfcf7ffbf93d03469a6,0xe96574b73aca4ee7ef,0x8c74e95e959dd9ce95,0x213a2100b13e940253,0x92e349f1ac210093e3,0x22bb90e95dc8f27e20,0x16fc]) (by decide+kernel)
def stopd6_11:=stops 40 [0x80937ce33412208e3,0x3106809232008484cb,0xc0822d230c41a0240c,0x2244c2100bd0491840,0xb2103100429430c401,0x206200822d43200a31,0x10459c610805e8240c,0x620469862008520618,0x208b40c8024e132c8,0x88cb0c402f41206188,0x5594e8404890309104,0x5584044a229232e714,0x7584d0122092373114,0x9d012208e33cd09104,0x88d7145444b908c70d,0x9ea28a40884d714520,0x5091938d122a123271,0x40d1a47a0c8c342891,0x28123523d0852446b0,0xa94dc6446a848d4912,0x11868512c454846586]
set_option maxHeartbeats 0 in
theorem stopl6_11:stopL6 stopd6_11:=stopg6 (stoph 58 513 [0x6c2240d089008907b6,0x12011206842c4a10a9,0xef6c2240d085c77b61,0xba8d1b410c868a10c0,0xe11292d38b2cb4f2d3,0x44a0a10d1cfdfedb34,0x422302220221056e78,0x9c089c342260d08983,0x5f08]) (by decide+kernel)
def stopd6_12:=stops 40 [0xe1880909ae4094c9d,0xe188341483ba0c41a2,0xd022d070c41a094a0,0x57d23202be24265862,0x34310682be818620d0,0x1883412141c8342533,0x42322454a7d395a1ce,0x7486206b862118d50c,0x1163b66786203b66b9,0x2d66a908c15a891520,0x3b66b908c15a6a908c,0x88f53cf0c40d72034e,0x511ae13442448b628c,0x911ab19ccd11aba024,0x4c2446f688488d7c51,0x4e70912bf442446b07,0xd8200910a0c24e08e3,0x4e904558cd8200658c,0xc66c915624e10248e3,0x7b068922e430fe8238,0x328a4]
set_option maxHeartbeats 0 in
theorem stopl6_12:stopL6 stopd6_12:=stopg6 (stoph 30 548 [0x1401140ee2bbcadacd,0x4d08a03453422809e1,0xcc2e7ba4d75cd4b9e3,0x972e1732]) (by decide+kernel)
def stopd6_13:=stops 40 [0xca7c73cb30d48954f2,0x1ce1858cb529f3d12c,0x22ba8d3441ea18b762,0x83c4318586a8630016,0x3000fc0c60e1e21811,0xd801c6d180048f80ef,0xc406f4d70c69e5b84,0x5054006491865048f3,0x1501393ac50543238c,0xeb5150e1f4a28123ac,0xae00250010b11f04a0,0x1d6a090a3ac109c8a3,0xb11400a8d44fc80094,0xdc9c78815038cb0054,0x6a65b0a6a7596a1810,0x553532cc494d4cb5a4,0x6a048eb14164d8e33,0x302008186735006b,0x3100541030d4091c7]
set_option maxHeartbeats 0 in
theorem stopl6_13:stopL6 stopd6_13:=stopg6 (stoph 29 553 [0x5d3cc9ac9628d669d9,0xeb7bc2f6c9332c954a,0xc596d72759665669ed,41]) (by decide+kernel)
def stopd6_14:=stops 40 [0x18605c0e30c13600d3,0x8f40c1365986e05427,0xd30c7a748f40c1a34,0xa879060037e6986055,0xa87906a84ae7906225,0x11ab9c61aa1c3c8302,0xc3091c61f61811c618,0x86049da71862428eb0,0xc430678238e0060471,0xcca7430238c3020d13,0x11c629a9de5a861bf2,0x91e62ca1811a69e218,0xbd24718605d0e35c18,0x862e72cc3121471860,0x862dd0471862a30471,0x2282c8e30c546e6e71,0x3248c50590669c6e7,0x92c50403240cb6c504,0x91238c5040323b540c,0x13602819741]
set_option maxHeartbeats 0 in
theorem stopl6_14:stopL6 stopd6_14:=stopg6 (stoph 36 554 [0x32ba016c7e3d965dc3,0xb2e804b44ef2d8032b,0x16662c8bd42ccc6517,0x6accca2]) (by decide+kernel)
def stopd6_15:=stops 40 [0xccb0552819613740ab,0x8eb0dda048eb01406f,0x8ba09b0028cb081a04,0x12148502a828cba84,0x3cc11566b350e1f528,0x122df36c96410032d,0x32e000247588f922ac,0x2cd3d447c11d700012,0x5260f5d054a5b39dfa,0xc16a352d82b4f5c43,0xc46160e454c15293ba,0x8b6583915c4e7a60f5,0x262a1c364118a86c87,0x2e7e60722a1366071b,0x4851d61ba6091f21e,0xe230b0f50f104a8f93,0x17388c1c3c71023078,0x985212613123e026cc,0x7898247c8230]
set_option maxHeartbeats 0 in
theorem stopl6_15:stopL6 stopd6_15:=stopg6 (stoph 20 554 [0xecb3ff665eb2f1c377,0x1448233032c9321cb4,0x18466]) (by decide+kernel)
def stopd6_16:=stops 40 [0xf26b660b530482b4f9,0xf261d0c91f2e826091,0x8e9186091d21026091,0xa84e8538c247198242,0x3750ba09b1438cb163,0xf5496cab804871961,0xd704d8a32cb27baa3f,0x5584d88146584df42a,0xcd3e426c51d61364b6,0x613619a28cb18b09b2,0x3655f809b2ae004d95,0x129d40828c426219e1,0xd020a3109882e81462,0x3ec51560828c40a4a4,0x28c52526810518a48d,0x8a92935d828cf505d8,0x49312c0950a4a4b02e,0x8f92dd04124a4b6a10,0x4a4d161049313d7104,0x2c43e48f92c2090a]
set_option maxHeartbeats 0 in
theorem stopl6_16:stopL6 stopd6_16:=stopg6 (stoph 15 563 [0xbdb7ffab34ed2d9643,0x2f17eacb]) (by decide+kernel)
def stopd6_17:=stops 40 [0xb92147596242662929,0xb12149196189247c9e,0x4975922e8964915668,0x65da4851d65bb12149,0x96d008524668a9c11c,0xe37451dcb0214f1494,0x51562f748b617b1808,0x91b6b820461248cf64,0x5923cdd1c9176b93f4,0x1921485ba4922ed70c,0x11938cf6c90a3ad709,0x7ba597d8817438c612,0x565de70ba045de5d17,0x1e8559ae8a2afa1ae9,0xac3bc60238dd347734,0x475877d22d83bc10a3,0xa3ac9744123af5742,0x3c9166103d091d7a89,0x4123dd3e5d]
set_option maxHeartbeats 0 in
theorem stopl6_17:stopL6 stopd6_17:=stopg6 (stoph 16 564 [0x6d91793dffb3ce5936,0x6fece3f3b2ef]) (by decide+kernel)
def stopd6_18:=stops 40 [0x60824918c0dd104929,0x1922ac60c4123ac204,0x3e04123ae00824758c,0x8133d2ec774d7c41e,0x6e96f97610230374e3,0x24374bb0810dd14758,0xdd147586e8bc8a3acd,0x59d6303744aceb1610,0x2cc91ee8a3ac374509,0x24758c33d2475ba892,0x3ac377b121494c00dd,0x38dd5490a3add4c90a,0x2eccfc90a3accfc612,0x23ac87c4ac9b08121f,0x758408c13338c610f9,0x2c2304cceb08113314,0x8dd5c91770090999d6,0x410219a798408c0cd3,0x60919c610219a28eb3,0x14758408918a3ac204,0x8124eb271a7f92]
set_option maxHeartbeats 0 in
theorem stopl6_18:stopL6 stopd6_18:=stopg6 (stoph 58 565 [0xcb00c4026b2c01634d,0x665e61630cb6972f97,0xb32cc8045f2c5ec2f6,0xec8be4140b0585f120,0xc8bd97b932ce26dfc9,0x27b0bd9d4c92a279a]) (by decide+kernel)
def stopd6_19:=stops 40 [0x812429238010248e3,0x75b245df808124719a,0x72a0648bb5012428cb,0xa3ac90a2df32d40c91,0xb0815071475840a828,0xb75f2428eb75d2428e,0xe4d243349b5092428e,0xd94ab763245dbb0922,0x2932ec62d42c91e449,0x2428eb1852648eb161,0x91c6316a1a48e3293,0xc91c63164851d63163,0x226c62c90a38c62dd9,0x8433451967723d9dc9,0xc02419a75bb4922ac5,0x3143c91d62c24be5d,0x8946923e0624a3491f,0x49214758c1892475a8,0x1248e976b189247c8c,0x1892428e9183]
set_option maxHeartbeats 0 in
theorem stopl6_19:stopL6 stopd6_19:=stopg6 (stoph 54 567 [0x80914090c090808fc6,0x99e4f6594ad0bd9091,0xbd917e3b22f6a65bc6,0xe12386848e52ccb378,0x5e1240c8bc24819645,0x490247190924677f64,0xce59bd909080920642,0x25b3]) (by decide+kernel)
def stopd6_20:=stops 40 [0xc97c4acbb5131848e3,0xf247be758918a12b32,0xf2428eb184be48eb25,0xeda48ab5152428eb25,0x925a9d70048c91d6,0x67c91d7012dc91d7,0xaddbc9177007e491d7,0xac34c90a3ad45c90a3,0x8d46490a3addc490a3,0xac3a490a3ad46490a3,0x28ebd04851c7a090a3,0x84eb244a228eb77324,0x1b095701dd4ab8008f,0x619e5ce559b08a2afc,0xc9b18a3adddcd8c51d,0x58a48f4020e91491bb,0x48c11f18a3ac10748e,0xe8200852065e3a010a,0xb377b14559f2821475,0x1dd51d28c77546c]
set_option maxHeartbeats 0 in
theorem stopl6_20:stopL6 stopd6_20:=stopg6 (stoph 22 585 [0x22165824f4b11ad2c3,0x8be5c7e178bcff1850,0x534f2db17]) (by decide+kernel)
def stop_d_6:=((((stopd6_0 ++ stopd6_1) ++ (stopd6_2 ++ (stopd6_3 ++ stopd6_4))) ++ ((stopd6_5 ++ stopd6_6) ++ (stopd6_7 ++ (stopd6_8 ++ stopd6_9)))) ++ (((stopd6_10 ++ stopd6_11) ++ (stopd6_12 ++ (stopd6_13 ++ stopd6_14))) ++ ((stopd6_15 ++ (stopd6_16 ++ stopd6_17)) ++ (stopd6_18 ++ (stopd6_19 ++ stopd6_20)))))
theorem stop_l_6:stopL6 stop_d_6:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl6_0 stopl6_1) (LevelN_append stopl6_2 (LevelN_append stopl6_3 stopl6_4))) (LevelN_append (LevelN_append stopl6_5 stopl6_6) (LevelN_append stopl6_7 (LevelN_append stopl6_8 stopl6_9)))) (LevelN_append (LevelN_append (LevelN_append stopl6_10 stopl6_11) (LevelN_append stopl6_12 (LevelN_append stopl6_13 stopl6_14))) (LevelN_append (LevelN_append stopl6_15 (LevelN_append stopl6_16 stopl6_17)) (LevelN_append stopl6_18 (LevelN_append stopl6_19 stopl6_20)))))
def stop_x_6:=toC16 stop_d_6
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_6:840=stop_d_6.length:=by decide+kernel
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 466 466 840 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nl:=840) (nx:=stop_x_6) hs stop_cfg stop_l_6 stop_n_6 rfl h
def stopd7_0:=stops 40 [0xf90481b1f2d8224bd,0x41f20903e1494a06c7,0x5084e260499768024c,0x14107ca028a8f84051,0x20224f941d0a084e4c,0x26143cd01410293928,0xf730a0869e7b0a167b,0xf9985051f730a0819,0x7080f9117285da0ec5,0xdb8985db84020f9177,0x5b8405c27d8e3b8407,0xf940a841e4e1c20147,0x9f283a083c9c981078,0x79a01078527220f044,0x869e3cf61e2cf64c3c,0xf0a3ee60819e3ee60,0xf28211e3e8f1b29773,0x521fc22e78bb41d8f1,0x98]
set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 117 466 [0xa4a99365c596750fd,0x84251225987fb62431,0xc804d349f64997f78d,0xf1e376ee7ba697a93e,0xe5e55234ff10bb905d,0x3197c57f8cbe3fc7c1,0xec61e6d818c63bfc48,0x9f21697cbcc3bfe065,0xb3413e94b67027f985,0xcd405972501909f4a5,0xfce3f00a844301c765,0x39fc8ff365b13e1b47,0x1031fcbf1fc71f8]) (by decide+kernel)
def stopd7_1:=stops 40 [0x885ba088a8fc3090bd,0x1c1c9d000891c7f6c,0xbd3000bd400151f880,0x4d8f50c81b1ea4c2d8,0xc4c25b806c1127ea06,0x3ee813097ec8984b70,0x41ea190503dc01309c,0x305296e18634b70c80,0xf50c8051ee181203cc,0x503ad050107ea06420,0x91f40040449fa090,0xf4bcc017600264bb40,0xe7e8e4982f4724c0e3,0xc7e872a0307ea03021,0x272090181c9c980891,0x60bd301125ea030707,0x5018387c824060f998,0x80c0a3f]
set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 94 494 [0x9d65fe62d0e4c97683,0x6010d9fbd72fb078d9,0xad9d75ebaf500eb108,0x79a010fd4022f557b7,0xacbf5645eb4dbd7ab0,0x80443aebaf835fcc2d,0xdb1c4907fb0e5f97f9,0xbef5265fe641620f30,0x7d5cdb565d63160e8d,0x35e6c2d]) (by decide+kernel)
def stopd7_2:=stops 40 [0xb0e51c92fc72443cbf,0xe1c93838fb0439238f,0x5fa01631c7ea08438f,0x30bf0e54020fd4bb1c,0xb0716e2022471fa1cb,0xd048050e4ac2647177,0x21381171c5fa0ec38f,0x5007988389c02401e6,0x15080893f5017a883f,0x78a8ce441f883a2a3f,0x12054213840a8bdc42,0x2054213c40a841c4e0,0xf9541125eaa3392f46,0x182f502a387c8240a8,0xe4118107c880ad2f75,0x83f4c05697a6041c3,0x1127e8877d2f49750,0x1f39f2090741094f41,0x4d440449f2804]
set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 74 505 [0x16d2f5086010d82e16,0x5083ebbfa00a9c0281,0xe5e815e9085b56c661,0xe2e5fe76f59379f9e9,0x73fcff00b26d3f39a6,0xa8ef54f0b64397cde,0x34e3fb2d4e65aefc3f,0xd3fcd10d3bff35ec5d,0]) (by decide+kernel)
def stopd7_3:=stops 40 [0x6a0107ca0135102939,0x8e29391028e1127c92,0x13b0420f98c3ea0102,0x3427620f513b1070f9,0x13b1028fd13b10b0f5,0x9820224dd9820224fd,0x840449f220224294fd,0x840449fa20e0449f20,0x41279fa2022451fae,0x4020f54031a20525a8,0x102067ea01021a7aec,0x608148ecc1014a6ea0,0x21a8aec4130422a82,0x2328260810347504c1,0x7282608388c8241304,0x10282951d4020e052a,0x4a8ca01014a49e8ea0,0x28041c0a5464120101,0x294020264f9402091f,0x9048040a4a46024021,0x202f3107ca0f420f]
set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 54 511 [0x69baea6ea6eba9baf3,0x45d3ea2f5908bd402c,0x3ab0be62e9f517acdd,0x909adf996a5f38bd40,0x7ff998659069f56375,0x1ccff]) (by decide+kernel)
def stopd7_4:=stops 40 [0xfa2147cbd1834020fd,0x41fa21484bd808041,0x523105ea0a420fcf08,0x4022e20fd0cf4020fd,0x67b2609a9e730f9cbb,0x59cc13510d3cf609a9,0xee609a8819f626a21a,0xf91171352ee609a8a3,0x3ac93661762ee49a80,0x2cf64c1473cc93500a,0xcfb9821a28e79ec147,0x773051c51f73040c51,0x8f622e28e5d8a39b29,0x65045d9a13b0479a5e,0x3ac10ff9362ca089b1,0x384d8b29c2ec4ec10a,0x84ec51ee707fc9b165,0x4b8b28a27c595612e6,0xd82ca]
set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 67 513 [0xcee21909a69b9acd8d,0xbb885de926dad234,0xdaa5ab5697b6ba9b2f,0x71f807510eb8edac82,0x4ee94ad49eda9063fd,0x598502d6f589649929,0x12906d985dc9eb6f]) (by decide+kernel)
def stopd7_5:=stops 40 [0x7ec61ff2745952fc9f,0x449fa9823f89df614,0x252ecc0448529fb31b,0xe0822451d61a23e825,0xbd822451fae822451d,0x1a7bcc24f2ffb04497,0x440cefd831a5bec983,0x1b1eb3063451df3063,0x294b740d8434f5d88,0x100819ef30e0529f7b,0x5ec4028f7d80901e7b,0xcbb981325d82402067,0x262c35f608696f30bc,0xe7b014c3cf608196fb,0xd830b7d808bbd930e1,0xd808b3d8b097d8b0b7,0x516fb130cb7d870b3,27]
set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 119 523 [0x952d46cada87adb677,0xaa89bd00f07529935b,0xd8436a609aec1f7700,0xb58bd4d70b00bb885d,0x3c155910758bd4826b,0x6cc3af564c51ba8868,0xd5914dacbf510d0783,0x5773fd0b64d5440221,0xb8b5a76d45abe7fd4e,0xcbcaba98d95de500a,0x5454ec9ca4e5320650,0x5b69e26bb21cb02695,0xab0e89d2bba1485886,3]) (by decide+kernel)
def stopd7_6:=stops 40 [0x869ed30494bd9948be,0xd3d665210d3da619a8,0x34c59821a79cc12510,0xa60869e731dfc434f,0xa60819d730434e1e6,0x28eb180a61d7309176,0x13e98e3fccf45d8298,0xcc0ab276605597b026,0x2a7280c1279faf023d,0x2ec45c294bf4060e05,0xa08f648294bb0990a5,0x242667c821ab14759,0x242567da02419a7da,0x991333e50121475a,0xf061325da00991475a,0x6132f0a5d84ca64976,0x76132f125dbc384c97,0x64bb1813255bc584c9,0x682]
set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 142 531 [0x32e4c21c1a5c9b4b93,0x43a1308702601d64c4,0xbe3a3774d54a9aac78,0x210c92d1842c4bad3b,0xc21f0217021e252d17,0x43c135421b25d69dd,0x4304b93087cc797569,0x5ed677b98be6779898,0xc2201ddbf0d7f3dda9,0xca8c2201dc1f1dab56,0xe11081a36a374bfbc1,0x4e0c22302223523d03,0x1f33a844c044a04487,0x11392fd754691a8f2f,0xa1141a3b5bbc75fc5e,0xa01f46d6a11484f17e,0x82b5357f17e8edfc22,0xd5c144f1784566bbfb,0x704f08b4345e11608f,0x117811]) (by decide+kernel)
def stopd7_7:=stops 40 [0x3ac264515613338bb,0x939760900699f30012,0x480eb340900a4ac12,0x421495867824075f8,0x2914758241d8525209,0x8a3ac1201171495825,0x9fa2ce0900a4ac108b,0x3825bbc68ff0100fc,0x3bde3c7f401a628fd4,0x8fd7910f52fd007a8a,0x4cb2ff420147ba0ed0,0x8bf63f7420847bc2,0x4022e4027ea014f2f5,0x3420a08f31051808e3,0x7620a0851d65c608bb,0x20a7bc01052dcb8ce1,0x20a5b9a105147b9a74,0x88285596a20b48b6f0,0x2e3144f]
set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 116 560 [0x1d415b1347597eac4f,0xa95e95c2ccb8c94a17,0xd426cac1d65bb5551b,0x8f373b32f40eb772cb,0xa8e9790ed767597984,0x94874bf5f0cbf56d6d,0x5e7acbd3972641b661,0xd36cd8fc334df9ad6b,0xb2f6657004327d8310,0x768bb9ac79a9797e1e,0x26213099c9adb2c417,0x349936482c986ddaa1,0x10bbdb]) (by decide+kernel)
def stopd7_8:=stops 40 [0x841451de2a2e8414f7,0x28eb04a565da668fee,0xe4b70df7c28ed042da,0x87c70f904a1f1f218b,0x410dcbe3af1027c79a,0xb4aa2df12a2dd42a2f,0xf4a9b1e3e8a2a6c7d0,0x6c7caa6c70fa04a9b1,0xb09c97aa1b1e3e5414,0xb750d8e1f2094363e5,0xa363cf10dc96f885a4,0xe204d8f3c4d8f1e788,0xc2df1022ef1363879,0x1e2cf1142cf12c2df1,0x22cf10e2df1442df1,0x45be24cf2df11c2cf1,0x621]
set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 111 573 [0x5409b4e56e7c1daced,0xe5f675359a7efd966,0x426da4fd667dfb2596,0x29a1eb8f3fd9665804,0x397d64d64421ca7fb3,0x86d2faca78bd66534,0x8d669c02c623436591,0xf49faf5a500cbcb1a9,0x3e862d404cb338ddd3,0x695914ccafe9965013,0xca9aa66510b2c92]) (by decide+kernel)
def stopd7_9:=stops 40 [0x1696c78f316928d8f3,0x5b3ca9e6f262d2d8f3,0x5b1c3cc10b4b63cc5a,0x49b62ec10dcb63ac5a,0xe3e5c362ecb146c7c8,0x4d8f92cd871fa59b1,0xa68b363d4b36387c96,0x4d8eb6c48bb2cd961e,0xffd362ec13614758c0,0x8230f8f9a4d8be4d11,0x532dcc562f4c3e387c,0x3ad34c7b242a65d861,0x7c7d942012ec11548a,0x1475b87c5c27d8e3b8,0x2013c5d9e52d2edc3e,0x3d43287c7ac27c78fa,0xf8eb0c09f1e6a193e,42]
set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 83 583 [0xa2a4a5136669b24d83,0x809a1a3ec937765106,0xf2ea69fea164935977,0x599e502cebae587d66,0xa00930d530cbab32c0,0xe1daef4ffd4d7086ca,0xc02ef8c9bc6adb3bb7,0x77b2cf30dffb3bf868,0x19d4d57d9]) (by decide+kernel)
def stopd7_10:=stops 40 [0x268b027c98807c48fa,0x68b3e149a9604f8525,0xb7c4851d61baf891f2,0x292b04a5e5dc004f8e,0x9f1d7e013e3acd027c,0x451d6094c451d619e0,0x8f516704f852560880,0xc516ef8704b73435af,0xb080024cfa3431dcd0,0xa226c80499364024cb,0x81267580093487d049,0x1267dc40931075808,0xc0024cf3501265da80,0x60024d91e61824cb30,0x2e4c0499760024c41f,0x265d96093107c98093,0x4986a9755824cbaac1,0xa093107d849886c7d8,0x541265da]
set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 59 568 [0xccb0f5955d65d4d643,0xca11d12b088d958b44,0x2eac849632c84761ba,0x95234cebb6daa1261,0x6424d193f532c22093,0xf5736799fa824d190f,0x9799cdcc9fa9909343,1]) (by decide+kernel)
def stopd7_11:=stops 40 [0x2060051322272820f9,0xc0051320800a324c8,0x40051320800a584c82,0x2888da0800a2c4c8d0,0x6688143ce004287980,0x61e6129143c820d196,0x1028799028b0d32051,0x3205051b6e881436c3,0x6d90129286d862050d,0x4446cc6285c9028116,0x4244a176121143ea31,0x7d068942e439ca083e,0x1325000a244ea90028,0xf900519244c8300289,0x243eab14487d182890,0x694ccb3845121f4515,0x1be5041f268554a1e2,0x1f21a2143cc80ca176,0x3000a]
set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 80 590 [0x2b72c7a5604ccd2802,0x5b15241279b52d4ddb,0x1c024c438f110b0869,0xfe95c02c62a65b332f,0xd24f300b2295e5b3ba,0x4b57e7b44b1f3e9279,0x32c82cb5dcb0086ccb,0xeaccb67d4b7ff9974b,0x14b7d]) (by decide+kernel)
def stopd7_12:=stops 40 [0x6180141c99062838f3,0x7da828c8f30ca0a1e,0xf4a1f6a0a083e5414a,0x28a8fa505051f6a06,0xc5a40143cf10028798,0xcfa28c9b1e618a363c,0x9330c5f650f300506b,0xa22618a323cc30028c,0x4c30028b1330c10a00,0x30c20e50f30c00a2c4,0x6418014dc99062940f,0x6188002889ca0c00a2,0xf30c10a50f30c30a1e,0x663cc31458698628b0,0x62820f35c18a1e618a,0xdd062879860bd28798,0x765190469e618a0a3c,0x23cc4940143e469401,0xd2802cc69403]
set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 128 601 [0x94cd1b4bba6683a583,0x74b67535dce144daed,0x639cc86cea6b26e84e,0x2010fef55b563b38f5,0x3a5a86882664e34c1b,0x9a61fd4396cc10f87e,0xec52255d34a8d67566,0x88432da5d29ca8086a,0xba4d4f12bc6421f4a8,0x69d59575652789970c,0x983e1a752a92bc98d6,0x2d15d93075c76b0aea,0x2a1d5d7a581e0eb4b5,0x8c753bbb5e91c]) (by decide+kernel)
def stopd7_13:=stops 40 [0xa00a324c690028c932,0x420f30050f05926224,0x87d2798d3802879946,0xe8a542e8014a87d002,0xe80141953e80089943,0x65d88f942ec0141993,0x50db00504b4fa287d,0x3465d80284c66dc00,0x20068c9b0ab0050f90,0xc7c9828a8f92c60a1f,0xad3e43c4c143e4c146,0x2a109c8d18e26cc140,0xa2821312c5151f258a,0x41f2585aca084c4b6,0x58989a2c5042621565,0x1966682eca1e658a08,0xe942e8a04aac3ccb0d,0xd0fb943c8b76287c97,0xf2e3d943672ec]
set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 72 613 [0x264da03ab63f0436c7,0x2e1a7af3671d794792,0x6b92ae9950eb6f279d,0x7e09b464c727a99643,0xfb259961f360eb8f49,0x3a61e934d655c26e03,0x7009d213786ea49a6f,0x6d21388138013884c2,0x96]) (by decide+kernel)
def stopd7_14:=stops 40 [0xac50994fa17bac50fa,0x9e22820f3281aa20f8,0xc943ed107d0b494107,0x9ea285fe798d694107,0x16b2812a79ea085287,0x763065041f69aa20bb,0x4107c945352ec60ca1,0x22820fa1a3105d85c9,0x1e6507e4bb19f285dd,0x912aca0e0966686b4a,0xd0d1ce2cca446b1a32,0xca1764ce50bb287de5,0x74942ec3a61143ec77,0x67a21143cf442287d8,0xa79f708a0e59e7a0a1,0x1c003e8a0a7977d8a0,0x3411c1e652a11c1e61,0x20e09b20e0bb]
set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 77 575 [0xca52d194cb4ba69269,0xbc09c809c409c8972c,0xd0272d2644cd09cc09,0x6973a6926ccb09c009,0x4e804da53e1289c9b6,0xe7eb2f3fcd0d9e67f8,0xd8654f3fe730c8d643,0x866f3cf09d4a79f772,0x1cfafc27715ba13b1c,0x4f604f404f257e13c,0x4fa04f8]) (by decide+kernel)
def stopd7_15:=stops 40 [0x1a5d847028eb70889b,0xc241475b80090fa701,0x3adc0088758beb82ad,0xa0bb70a001f6e2208,0xec3380079867000fb7,0xe00323cc3382cc3382,0xb1777000fb700281d6,0x6d8e3b8006db80020f,0x82edc001475b8005c2,0xf6e130a3adc182e5c1,0x7cb81972ec5ddc0cb9,0x97652a2ee5d9617770,0xe6cbb799705d8e38bb,0x7b82ec5dca3dc1f6e1,0x9967020f9707765d94,0x2ecd16707994a96707,0xc562ecb381475b8095,1]
set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 90 638 [0xe2cc596659afd42cf6,0x68253281759e0b13df,0x991b841f82d07bade1,0x7eda123d072627b4c4,0x9640b326f80a8642cd,0x324180b2c805940c85,0x9ea999dfcb3510a655,0x530884de5aae4022f8,0x91eccb4dd16ab7fe5b,0x1058b446f677f00a6e]) (by decide+kernel)
def stopd7_16:=stops 40 [0x2edc2a107db810d8fb,0xeb82ecef5c083edc2a,0x538107db8107767d9d,0x3adc080953ef5382ef,0xa34bb702051d6e3a08,0xdb80872edc25c976e0,0x79327108ab701a65,0x79320800f584c8206,0x1cf1e400f22368d040,0x62078f33440f1e6102,0xa640f0a36dd103c6d8,0xcdb2025278db0c40f1,0x3c88d98c78b9207822,0xd848478fa3c3b65dc6,0x8b90e71078f90913c5,0x489928007922741a27,0xc90fa307921f21801e,0x211e487d563]
set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 67 643 [0xa55bfb25326590a486,0x52d90a44dfd2a4c9bc,0x264b27ca34ccb27ca4,0x2ae99d43cde14a0c85,0x8e430a54c0d7e6f271,0x1f8612b0a600a5c0a5,0xc3810a640a64d0cbe7,0xc214d141c78534418a,0x414d8c183105364189,0x1965d7c5285f1]) (by decide+kernel)
def stopd7_17:=stops 40 [0xe640678bb0df1078f9,0x1c79980078f90d10f1,0xc39325000f0e4e831e,0x78f30ca001e4cc3003,0x8f1e6a00323c998650,0xa078fb5020e78fb50c,0x40de9e3ed4083c7ca8,0xfa507851f6e941e3ed,0x1e3cf1003c79805478,0x20e78f364d8f1e619b,0x801edc9906a078f30c,0x3003c99ca0c00f2641,0x663c79862000f226b8,0x30c20f1e6b831e3cc3,0x79ba0c78f30c17a78f,0xe3ec01e0f53e831e14,0xe3ec69c01e3cc9a401,0xf17402a1e3e8c0401,0x2de00f1f75]
set_option maxHeartbeats 0 in
theorem stopl7_17:stopL7 stopd7_17:=stopg7 (stoph 64 639 [0x4e014e01b38ab1ea4a,0x7fb41289878f60f1e1,0xe3c9642840ff0a0c96,0x850a338f17d90c9b2c,0x78974dd0c29d20642f,0x120510053a4b0a180a,0x14518f17d9c78bec85,0xfe2f866e26429a2064,0x5f0a78c7862f9]) (by decide+kernel)
def stopd7_18:=stops 40 [0x3e4b183c7cf60078fb,0x78f930d8f1f26151e,0x3d4fa30782b4f90f13,0x1e3e4b2a1079394c78,0x83c9896d420f262595,0x8f1f2682ecf1e668b0,0x79bce8f66ce78bb2dd,0x53ec5bc41e3e71083c,0x78fb2673c5d9339e0f,0x1e3ec77cf1762de3be,0x423c7d8749e2ec3a61,0x1e7a0f167a211e3cf4,0x243d853cf1770872cf,0x9879f2f489d517a180,0x888de680121dcf423b,0xda324446ec6485e804,0x8c2093803d82002053,0xcd842dc2093823]
set_option maxHeartbeats 0 in
theorem stopl7_18:stopL7 stopd7_18:=stopg7 (stoph 55 671 [0x3fc5f6649649f17cff,0x87cd997a13fc5f838f,0xfcd17c3a0b21cb8ff9,0x17e02cdd8706a90cb8,0xc1aaee5c48a0d4592,0xb9e218b21caeb306a7,0x885]) (by decide+kernel)
def stopd7_19:=stops 40 [0x98401b8f60b50800f6,0x21ec129003d8202dc7,0x899040401226400525,0x7b04049052461001c4,0x21e4f841632f424248,0x4449820601113620,0x87887b400910e7083,0xe1884435c844146784,0x3f0246215e42204599,0xc8b040c00726c10c00,0x96e1800a49ee1002c1,0x503dc2061073dc30a4,0x40073840c080266103,0xc0111ae180223dc33,0x2dc2060479840c00f6,0x2dc31025c33429c334,0xee82063dc32225c322,0x3400c8e7081851e]
set_option maxHeartbeats 0 in
theorem stopl7_19:stopL7 stopd7_19:=stopg7 (stoph 91 672 [0xca4d65960dd27cf15d,0x97015b54d0b0a8c0a8,0x2dd841520ab7882a41,0x4a73ded42ddc42dcb4,0xd215284b349b854c05,0x716d86f74854e53aed,0x501548a9a0aa00aa05,0x15614eb642ab2db215,0x2855a4a1558f6e1a5c,0xa157977cf0ab872d1b,0x4055e07856205603d8,0xa01568156815982856,0x15894caf6ee158015]) (by decide+kernel)
def stopd7_20:=stops 40 [0xd7223005e806488d7,0x80504ac88c7d00292b,0x200247d040540eb080,0x33083010048c0302ec,0x1b6d01003acd040401,0xa3e820200292b04011,0x1c3ac76401761007,0xec1047cb7007111b6d,0xd7801001ee1000969,0x5275b415f0075c0080,0x300446ec6005eb4004,0x2800c93608194004da,0xa000a49fc114323d82,0x1400389d0404a00274,0x400b09b0418a0026c1,0x589b1a08a0026c11,0x80088de500111fc114,0x7b1db802f8262007b2,0x2326c]
set_option maxHeartbeats 0 in
theorem stopl7_20:stopL7 stopd7_20:=stopg7 (stoph 111 679 [0xd8617d0ad40ad46d69,0x60d7f0ae0142b7030a,0xf00aec0ae80ae40ad8,0x1570c15f015e92020a,0x32160015f815c015b8,0xb0c0b080afc7290582,0x82ba02af196430ae40,0xaf00ac4142bb02b01,0xcf30b10a42c402c019,0x2edce26161148a1608,0xb100ae80ac8642c31c,0xc2c50dc2b4182b3350,0x2c825d2e416381631c,0x581650164816304e5c,0xcd25d2e41660164816,0x3a78fcc2c802c725c2,0x2e16712cb859605942,0x272f2b21921679]) (by decide+kernel)
def stopd7_21:=stops 40 [0x4d8300446f006c88de,0xc1800a49ec10300149,0x4d830a496c1030a49e,0xc97040c01360818066,0x18005fa64103050804,0x801c4c820604013208,0xbd007b0601b8f6081,0x310008b04006d27b04,0x6680136341001ec10,0x52d260819a004982,0x449b13586007b040c,0x447b040c01122c1030,0x23511bc18022358300,0xc9260814201926400,0x88d608019224582340,0x2926f04223007e0064,0xe202924f00444f1000,0xa0834e00f6084d200f,0xec5802237820201412,0x45600be09a801]
set_option maxHeartbeats 0 in
theorem stopl7_21:stopL7 stopd7_21:=stopg7 (stoph 103 709 [0xd216804ca16718f976,0xa42d102d12997631d2,0xa16a016981690aebca,0x600b5c0b580b545e54,0x657430b681450b640b,0xb449715d7b0b58576,0x50b6c142d7179467a5,0xb78970b747b142dc0,0x691285c04b485be19e,0xa16e816e016c016a01,0xc7b4b85c605c405c24,0x24dd946b82da02d925,0x2d025d8d752a426595,0xdf05a263c2cf02e40,0x7965c30b94945742d1,0xe7379]) (by decide+kernel)
def stopd7_22:=stops 40 [0x904006067d001088de,0x2840584c820c0a1009,0xb1323410284026410,0x7d05080446d040a10,0xc82000bfb099041430,0x2fd11b4682000bf4,0x820c040122080181f4,0x23404012a34101004c,0x20088da0808022468,0x1076401f4101001495,0x1a0038951a0800e264,0x1c446d04007112341,0x2002993d8208f803d8,0x26801001ad002003d8,0x608300224582341801,0x82340161260800aacf,0x8009b4f60802c2245,0x4c109b4b634109b4f6,0xd0400296931a08d002,0x40089163410800458,0x1e02003d8d]
set_option maxHeartbeats 0 in
theorem stopl7_22:stopL7 stopd7_22:=stopg7 (stoph 99 742 [0x9e6fc2a5a981538ca5,0x502539a24b9d27c53a,0xea86583d3acca5e68c,0xce76027798580bdc62,0xbaf66fa555cf621709,0xe95575201a59960ca2,0x6709388aeb0597591b,0x74974b936567386997,0x110c32992093b3045,0x5ec9baf62b36098482,0x15434bdcce1]) (by decide+kernel)
def stopd7_23:=stops 40 [0xec10ab4b60855a00f6,0xb046801624c10a6c01,0x8d057c025410022588,0x40a930468008a52a0,0x2d119cd00223382340,0xd14be200111bc005,0x22470246007e1a28fc,0x237820045b91609180,0x88dc8c0111b91802,0x9bcf51510800f6297,0x1bb305e8431b8f5086,0x4d91c7e843015a3935,0x6071ba10c2c1c8a98,0x8602b4f50860fc4f52,0xd4218387c840460f90,0x60f50862c1ea106183,0x5a182b4218587a9a08,0x8c222748182748182f,0x1290e3d]
set_option maxHeartbeats 0 in
theorem stopl7_23:stopL7 stopd7_23:=stopg7 (stoph 89 762 [0x13fc015ed39299d145,0xef524b33dc2a861a5c,0xce639d8f245cde265c,0x51ea58dd8e71349bb1,0x6f8e71bb9e3bce798f,0x1bbcc89a8a2299894c,0x7a6b1c8580442c1864,0xc518bf4b3dc4d36f7,0xdb5b26a828d23697b3,0x8110b104c268051b5a,1]) (by decide+kernel)
def stopd7_24:=stops 40 [0x6e1021c71ec9ae38b7,0xdd8e3dc6ef716e1871,0x61bb2dc6ed60e35c30,0x1761ca409f343765b8,0x21c6d8418087246c07,0xc21f996e40e0e36c80,0x8d720b071af0020e35,0x3264106024c9106203,0x1ec1012614951a0809,0x4565ef80898f680113,0x4b10106e966820ed2c,0xba5880d09ba5842237,0x4e17608684bb2d1911,0xe88a3acd021d13cc68,0xe7a31fcd0e88a3dc10,0x3c24fbd28fe10c14b,0xd720f4e4f90cc28cf2,0x62198]
set_option maxHeartbeats 0 in
theorem stopl7_24:stopL7 stopd7_24:=stopg7 (stoph 48 768 [0x86180a1818181088a6,0xe861c061a060a6fe6,0x14e183818781870183,0x2c1618501878eba184,0x286202ca9da70c300c,0xf2e18881880e8a1888,0xaf9eb6f5d6517e4c54,0x357ff]) (by decide+kernel)
def stopd7_25:=stops 40 [0xf412398af219822ccf,0xac7b04ac70fa080ab1,0x412b1ec12b583d820c,0x44f34ac5704acb0f63,0xb820c0491ae605dd64,0x1b63f608bb5c4011b6,0xec616e3f670bb5c40e,0xf6343f65b8fdd82dc7,0xac2dd710586bae0948,0x8e69027d706206b8fd,0xcc212e883dc26ae87b,0x28f7741351ee135023,0x88acbb8c4565e84d4,0x5d0eb4db1fc8ace176,0x9188605d90e84f840,0x20db680841d6106021,0x108446d9004]
set_option maxHeartbeats 0 in
theorem stopl7_25:stopL7 stopd7_25:=stopg7 (stoph 52 786 [0x8858d60900696e7eb,0x4d36d8058d00807560,0xcb6b3be3e7cc28d9,0x3100b73f9cde7349f,0x81358832b1b1109b6c,74]) (by decide+kernel)
def stopd7_26:=stops 40 [0x58ec882ec20210292b,0x11b64041c36da08387,0x60cb70830620f71071,0x780820f7801041ee10,0xacfd5a083b4252107b,0x75a082293ada0af883,0x326c8181977184223,0x10284f3303444d903,0x814348f23440284f38,0x142b0d320142b0f30,0x440284db0c40284f32,0xc40284d32014228db7,0x8459b6404a4284db0,0xc6446c850c62e4805,0x221425d840a1847d05,0x41433cca5420a19e61,0xb202864d901432ecd0,0x9e61050c51d6286889,0x18805f9e668805f]
set_option maxHeartbeats 0 in
theorem stopl7_26:stopL7 stopd7_26:=stopg7 (stoph 63 790 [0x272e68be18d9af3b5b,0x987524cd0c74970c70,0xaeee4db554b6a89c64,0x5c31e24e54bbd218f0,0x492bbbab863e3bc829,0xf31a57e7d3ce90c7c9,0x12bf0c80e7d7ead5f9,0x325032403230322032,0xa7d0640064233c3260,0xc9c]) (by decide+kernel)
def stopd7_27:=stops 40 [0x2017e28db74402fcdb,0x4a42fcdb0c402fcd3,0x60bf2e4805f8459b64,0x17e3b65dc60bf446cc,0x84885f97612105f9f4,0x842419a7d84242f279,0xcc20c247184242567d,0x409176d09156682123,0x491136491176409136,0xb08c05e4f3084851d6,0x308c0674fb08c0454f,0x2acd0460798418c0e,0x22ec83026c8302eda3,0x761180a3ad82226d82,0x22a5db03c92ecf1d81,0xed80ce9769bac0bb60,0x3014558c60519e5b02]
set_option maxHeartbeats 0 in
theorem stopl7_27:stopL7 stopd7_27:=stopg7 (stoph 240 801 [0x3282aa419201938d8f,0xc98a3d0650064a5548,0x21ac8a5acc983547a0,0x5819515c20ca497bfb,0xc09ecac0b9f2f9b219,0x9701f2c32d34713c32,0x21f2f9cfcbfb219781,0xf0cc80cc497af86607,0x9a19b8329390ccc0d7,0x336033533706522fe1,0x978339033839643370,0x4b5f0cd00cc0961971,0x33b1d74bb35067431,0xfe19f019e8e7a9c33c,0x5f36b841a0019f9afe,0xd08a51868238e4747f,0x43433d39ec520d0c0,0xe068c068a068837e0d,0x94069236e278690068,0xe033b034c034b39f06,0xf0d340d2467b5e3433,0x68a73e0d380d08375,0xa406a206a0069e0694,0xa01a301a981a11af86,0xfc0d340d54dfe8b41a,0x28b41ab01a38d38d0c,0x1a401ac01ab8d3833f,0x35b035a034d39e1ac8,0xa58cf83430340033c0,0x2379a1ab01a901a881,0xd786591a1ae81ae17e,0x3e6fdfc360035f37f0,0x3b2723d7cd85506c22,0x5fc3640363036205e5,0xdf5c2dfc36603650d,0x369036831f23e8c367,0xdac9ed6fe1b50693c,0x2035f035c39ecf0db0,0xd8b836b03680365036,0x42a836e036d1c3c127,0xd800d746786e006de,0x1e0db00da40d900d8c,0x60e]) (by decide+kernel)
def stopd7_28:=stops 40 [0x1c00808e30808a64e3,0x84203012061080c049,0x418091206106024491,0x40410e99040410e798,0x1246682021374c8d0,0x12266821004999a08d,0x2244cd1004799a0840,0x8f33408614f334101,0x12466820214919a0c,0x1213afc0404719af01,0xd0119641a023ac202,0x3336b0455b40488cb2,0x1080208b4ac2062009,0xb200911b61010459d6,0x84010a42c21004292,0x80208b42c206200913,0x6188023cc55c117610,0xcb200851d64010459d,0x26d8ab90046d900428,0x3100469900434]
set_option maxHeartbeats 0 in
theorem stopl7_28:stopL7 stopd7_28:=stopg7 (stoph 173 881 [0x915ea2f51a8814d02a,0xbf3470f62effc4022b,0x9af5149d90b462c79a,0xb36ea313ac8150885,0xb44160b7e22d6859d1,0xa7a7c4f71d24a40c48,0x3458b8e94d35cf73d1,0x22b0ac6b2d69d8567b,0x86dcd94e17fdab373a,0xf9e259336fb9e4180c,0x5f70aaa0542e167dc6,0x1cef2905aa54213794,0x2e17426187c2c4c318,0x4a170a5f8e344170b4,0x3d65a15c356a94871c,0x71a20c0eaf90af6218,0xc1eb45486af42b862,0xa715a5616deb4faa31,0x3f59ead8b6fad38875,0x9f47588a34fa8045d7,0x445d6]) (by decide+kernel)
def stopd7_29:=stops 40 [0x63e5ea47b200822ccb,0x448c84042912161014,0x28584048b722610146,0x462e41462ec2024424,0x9051911b60852232c1,0x6582297446c828c88d,0x1451d65ce3d8244242,0x292b080861c5254086,0x92b080a10a4a820284,0x4ad4dc10a3ac202ec2,0x61220851d61024410a,0x2ac24411561024411d,0x26c87a26c87a2eda7a,0x203b25db41d92afd22,0xc3cc7651136407649b,0x6870cb20d0e1d66881,0x640e2236da1c446590,0x55ce1762ae40e1f]
set_option maxHeartbeats 0 in
theorem stopl7_29:stopL7 stopd7_29:=stopg7 (stoph 86 818 [0x1aa8687340ad36ad45,0xac07380a1c98f61bf0,0x4f61bf81ab86872606,0x358038c039c039d082,0xc3bb52c6f3b336379c,0x36f196e78a1cf02873,0xe7cd7d6db21ac82f3c,0xd1cf943a0050dc0e70,0x942a945e7eadcfb61a,0x507380a1c481d081ad,0x1407460b6c3a2056a1,0xfed87487389dcfaf07,3]) (by decide+kernel)
def stopd7_30:=stops 40 [0xd8ab90386d862070f3,0x3e43103869901a1386,0x85d848c7112321231c,0x6631c446dc6385cc63,0x96e52e7111b318e223,0x833e7bb429929c2110,0x1067cf60833e5bc00,0x107e4f78010d2cf68,0x5e004207bc008d0e78,0x14f7801111af002103,0x1481ee10514b780105,0x28a40d7203111ae105,0x646448a841918f508,0x216111ae1111109ae1,0xc12358448a848d60f5,0x3dbc040873d821d113,0xe6823415f48fc04137,0xd7344052ce73441a1c,0x1a2088]
set_option maxHeartbeats 0 in
theorem stopl7_30:stopL7 stopd7_30:=stopg7 (stoph 81 932 [0x2016462fd228be2fdb,0xfe7e67ff3f37b462fd,0x759733495899f15a85,0x2ad2fe9761ceb1ea5d,0x673ab79d7b5dd2f602,0x4b804557ce8ab3a5d9,0x54f3a2100aae61557,0x166afa2f6ab9856108,0xca394f1b4d2ab8b34a,0xa4f85cfc3]) (by decide+kernel)
def stopd7_31:=stops 40 [0x41080a45cd3a084117,0x4202528bf80840f73,0x1081ae6821008b45cd,0xdcd29c96e6855cb7f0,0x46448a9a0918f55391,0x7f018b7f01111ae682,0x13dcd04847b1a0908f,0x6da5b9a0912dcd0409,0x12912a9e41137cb708,0x7b046948e6094b71ec,0x911ec10852358210a4,0x29b445b84a488d6094,0xc720d161ce5368897,0xbac2dc822586b9068b,0x246587a8ab90586b8a,0xa405c49e091912c454,0x687b9012127c212997,0xe883433c310]
set_option maxHeartbeats 0 in
theorem stopl7_31:stopL7 stopd7_31:=stopg7 (stoph 83 899 [0xe9e4f6d2f4ea69457b,0x365ea04c2d3e985b5e,0xb4b34c4d2469a68d87,0xcf74f3db5d3cfb6d48,0xc3ac09ba1d58af1f9e,0x1d701d601d681d604,0x5863875e12289141d6,0xd20eb4d750ec07c507,0x1d791d20eb80ec0d71,0xd901d9149a1d881d80,0x81da01d98cee1d98c1,0x1da01da]) (by decide+kernel)
def stopd7_32:=stops 40 [0x33c310686b906828cf,0x2bc83408b33c834129,0x8b42bc2348477341db,0x57ceb082be2427584,0xbe88cb20d057ccb20d,0x8a4cb20d08a4eb682,0x94ced6845288cb20d,0x20d0e720d0484cf08d,0x335a462b4310686386,0x15f2ad395a15ed2322,0x52cc70c4052ce736b,0x852d119b1852cad0c4,0x8184a4f70c4111ef1,0x8402f4f7081822cf7,0xee8206208b862088d7,0x487908c5e840c40522,0xe821008b43c2101291,0xb8d721189d211911ba,0x2e9204f9045]
set_option maxHeartbeats 0 in
theorem stopl7_32:stopL7 stopd7_32:=stopg7 (stoph 98 949 [0xc4822a7eb8135d885,0xfc110bcf7b00de6851,0xd68a10a0ea3abb045c,0x16308045667b2a3482,0x98b6d802c120805826,0xdb7b7797d6692ce925,0xcbdaeadade975dcae2,0x85b494eebf9134d818,0xb697f1348a35c196de,0x8af6ef6c8f21cb5c0d,0x99744d43d28589733b,0x1425798287]) (by decide+kernel)
def stopd7_33:=stops 40 [0x2e821045dd0420290f,0x31012945c80ed93e2a,0x2f4d708188045a2e10,0x69c4a5178c889d0840,0x5a1e404a476cdf0840,0x2fc55c316e10809484,0x8bf1572028df15708b,0x880a35c304596e2ae2,0x4f8b79027c807a93e1,0x1166f8ab86206b90ec,0x13e2ae79e40df15720,0x904e127c86225cf3c8,0x862017a6b86201166b,0x593e4069c974e7204f,0x2b5126a1236e3d483d,0x5acf58c34288fd0918,0x488de09182b4f50918,0x4645b915091444f848,0xb5122a1230b5a24542,0x9182]
set_option maxHeartbeats 0 in
theorem stopl7_33:stopL7 stopd7_33:=stopg7 (stoph 120 961 [0x74b4ef1a5edddeddc5,0xee269146bc22dbc088,0xc5476e25bd2f61b712,0x2ef6c021e316c3c61d,0xe5d6ceb6f5b7adbd40,0x5284b7295df58b59d4,0x1e3869b2db4db4abed,0x176d4f4aab83c735b6,0x8551daa4e96d52bbeb,0xcd945b45f57d2d4a9f,0xb18a83c83598c90f54,0x1b39225c698a83c835,0x53d4879236b34c85eb,0x1e593a2109a88a0f28,0x343cc002413211a]) (by decide+kernel)
def stopd7_34:=stops 40 [0x8c34288dd8c45688dd,0x84a688dd29d0888d7,0x8bd8cd911fb184f4bc,0x3d09113f182b4bd8ca,0x84f511b9d9113f0911,0xec66c88dd8ca911bb1,0xec60ad446e878c6446,0xd113a4a6889f0d1444,0x9def5a3f841df2f894,0x423ddd04895ee82048,0xa211ec103a611fc134,0xfdebc7f084a228f709,0x27784d01227b9e68a2,0x2dcf34244bf0812225,0x71fa12225257e8091,0x73883e439d517a1ce6,0xc40a3f439c41c3e410,0x253b2ec39]
set_option maxHeartbeats 0 in
theorem stopl7_34:stopL7 stopd7_34:=stopg7 (stoph 97 766 [0x5f0f30343b11b9cd37,0xc829343b2039d03aa0,0x9a7d93cff64ffae783,0xc9f370f3c943ce3987,0x7461e6069bb9e279fe,0xba6935ed1f334dc5f0,0xe1e696e6c5cf179f4d,0xf03c9059b173c3ce25,0x9e2eb6cd370e7c943c,0xb7baa5079407424d8b,0xd9b6e6c5cf343a22dd,0xf3c3d01eea94287467,0x87d3beba9a5420ed]) (by decide+kernel)
def stopd7_35:=stops 40 [0xe7ec28fd041ce28eb,0xd61849cb718f0090f6,0x4e080244a849c10469,0x360921d63360121bc2,0xc66c013e24e0801d63,0x48ab1270420eb4e91f,0x85a862dc66c115624e,0x875860490f30b50c4b,0xda9e8bea7a3f8fe824,0xfe96e55e28bf0455e5,0x208d3ac30208d3cc30,0x48234bb3011a5e8fe8,0x50c01222c0823451d6,0x55000fe0b50c00d70b,0x14fcbe0b50c00f60b,0xabd9956f623da9f8fc,0xa20121f81d61a25e85,0x4e0121ec0834521f21,1]
set_option maxHeartbeats 0 in
theorem stopl7_35:stopL7 stopd7_35:=stopg7 (stoph 59 977 [0xc530698a7b00b6b6f5,0x927b1086014c100594,0xb4b6009ac014c932c9,0xea1151f0f74c29a200,0x8032804535b5b7a9b4,0x9a7b7d65f3761e1bd0,0x66af]) (by decide+kernel)
def stopd7_36:=stops 40 [0x29d0490eb0a70490f3,0x7a08344bb0eb01b8de,0x1385c820d12e434401,0x8b12dc5da801b8fe0d,0x6e875982f430758048,0x5e875821475875981c,0x48b709d0090de16348,0xcc00487e180090fe0d,0x121dd51217c0a8243a,0x7a487d002490fa01c,0xbe514801fc1a9243d8,0x6a45b06a400f65148,0x19400489b52004aa7d,0x9400489d2800c9226c,0x45a5f28007122740,0x4b8300489b620090f6,0x1801c4899060401226,0x7b5487b062001222c,0]
set_option maxHeartbeats 0 in
theorem stopl7_36:stopL7 stopd7_36:=stopg7 (stoph 41 984 [0xeb0283c31790086dcf,0x50c034ec1b22c93716,0x944201645c79dbac4c,0x2bacbacd38b2b3083]) (by decide+kernel)
def stopd7_37:=stops 40 [0x1a70090f62690090fe,0x5003f72f8100a0912a,0x3d4c0d797a08024149,0x3f46a4c243d429cc24,0x6e5e9822d2f5504c0e,0x118487c984c90fc30f,0x24c90525460e243e4,0xbe0a31090fc307485f,0xc882f4113297660a90,0x17bac90f63fbac5f1f,0xd02ac90faac7fa90f6,0x2ec3544243f2b1c487,0x9243cc17448758222d,0xdbc51d64920a3ac204,0x11b88a3ac11b795608,0x49052540861d20a4a8,0x7d217c0bb241495828,0x74c2487f2a18a2fc7,0x3442487b]
set_option maxHeartbeats 0 in
theorem stopl7_37:stopL7 stopd7_37:=stopg7 (stoph 33 768 [0xb30e927e9d83359943,0x32c3d529cd0e9f9862,0x75b66bdf3eacdbb3ab,0x251]) (by decide+kernel)
def stopd7_38:=stops 40 [0xea6855441eba8554b5,0x3d430aa96a1855401,0x5b9a1553ff3d4d0aa8,0x1f26042c2b4f52b10c,0xf92031cf2ec37c73c4,0xb9018f19761be2078c,0xd517a1837cb729f885,0x6f881476885452f437,0x901aa39764067a25d8,0x723f94f8ee53e1be5b,0xe79e6f7a3dbdd8f6f,0x20093e1a20f19e61a2,0x316ef7e3e8840127c0,0x17d0c00d72a51fc5f4,0x5e8beaa495600a949f,0xa62f458c017a2c629e,0x408797e2c6f825e8b1,0x610f2dd]
set_option maxHeartbeats 0 in
theorem stopl7_38:stopL7 stopd7_38:=stopg7 (stoph 56 987 [0x71f5326777ffd17567,0xda9f56590c3f59b500,0x7ec2b9c890075c7db,0xb2c8b743f9faaeac8d,0xef39a1d3ab6bef39a1,0x16cd2efd807587]) (by decide+kernel)
def stopd7_39:=stops 40 [0x3bd444a077865110f7,0x910e70d1281cea220a,0xc17b10e70ca965b861,0xcf11f8857868828e70,0xa20bd30f865ec00110,0xdaa2084d4d1a696e69,0xa30710af1838820ef2,0xe13a1801ee5870c41e,0x25c27430035c274316,0x106e84e80646b84e86,0x8dccdd09dac4f04e96,0x6188374c06193a13a5,0xd0c5b960c3403374b0,0x58dd4bd2c6ea20fd54,0x7a863038f7506071fa,0xb7300130e4703181c,0xe980070fb30c8b70c6,0x18c003d4318007]
set_option maxHeartbeats 0 in
theorem stopl7_39:stopL7 stopd7_39:=stopg7 (stoph 51 990 [0xdacb5dbb3a87acde8d,0xb58ad6a2b0542a85cb,0x335a2b7b3942885db2,0x61aac646804d6574e9,0xd5ed97b166ea0d9c35,0x9da6756d61a74b9cff,2]) (by decide+kernel)
def stopd7_40:=stops 40 [0xc8f50c60b50c60bd,0x3f4c00547e18645a98,0xe1f208c003e4c000ad,0xb0dd0853000dd3000,0x80586b8611b1c7a980,0xe1ca18b70e5505f853,0xc7da86438f70ca071e,0xb0722ea0e0e3ec1281,0x471af283001c8b0600,0xe38f60cb071ae1821,0x31c1c79860438f30c1,0x20098723402a0e378,0x4004871f40131c1c8d,0x846c00e4d031800393,0x829c01ec14ea001fc1,0xe4e8009c8e3faa0fc1,0x45940058391e5000e0,0xc83020039320c0160e,0xc00e0e4]
set_option maxHeartbeats 0 in
theorem stopl7_40:stopL7 stopd7_40:=stopg7 (stoph 86 993 [0xd851d5ecd515310836,0x62da5fa43d5f441904,0xdec83aa7c8dc9c3e7d,0xe8150eb20f3b32ea60,0xaf5d33653db2fb2d66,0x8c268681a7a5427f9b,0x6648389aa77b462e40,0x3ee8390508750e9669,0x6b4e50ba7516a0aa41,0x2597145ae54e5]) (by decide+kernel)
def stopd7_41:=stops 40 [0xab400e378b00583916,0x865001622e194323dc,0x30ca006e4d8328a07b,0xee186283dc32800713,0x505f8650b0d70ca161,0x6f4f70ca0794f50bd,0xc32a796e186f4b70ca,0xf70ca0e1e6181283c,0x147b8620a0d70c17aa,0x642727b8fea82fc328,0x19266a2900649b00,0x323899a8a0c8f73775,0x321393dc535916ea00,0xd8d28647bb21392dd4,0x1e6a049591eaa29323,0x1eea0d5591e66eea19,0x70f304a191e6a06f59,0x80f52fd432147ba864,0x1a7505ba]
set_option maxHeartbeats 0 in
theorem stopl7_41:stopL7 stopd7_41:=stopg7 (stoph 77 985 [0x6403adbd76c39badb5,0xe69b6ebac02687ce6b,0xc87d04d099c091badd,0x6e04b50fa43433699a,0x66eb6cd0fa097375ca,0xb6c3ea1996d060197d,0xb57e9f5cbfb2feeace,0xb27abb930fac9727ae,0x35d6dd]) (by decide+kernel)
def stopd7_42:=stops 40 [0x5f88389c97ea0fa4b7,0xf681df404e4bf14da0,0xa5150be04a281d6a06,0x94001733fa52800713,0xc53402c35d4004053f,0x56a00123ec1001393e,0x2fd400f47d8c04a002,0x9e5fa80025a7f08fa8,0x102725ec05000df006,0x2ed408387c825020f9,0x9a28bf14d585b8a682,0xb1bd1392fdf15417e2,0x8a2fdd09c97e084e4b,0x37a28ef50aa25f89c,0x4758c04a0eb5048bb5,0xa834f2fd47a2ec1281,0x1e1417f01417e69e3f]
set_option maxHeartbeats 0 in
theorem stopl7_42:stopL7 stopd7_42:=stopg7 (stoph 74 1004 [0xac42c1eb6fd6975975,0x4320cbac02c8fa7a93,0x442c86c932359910a8,0x74f29b4f2805245216,0xcac69bacbaea4f3b1,0x675b6c6b4b5fc337d0,0xcbcb93665d4a88221,0xd0]) (by decide+kernel)
def stopd7_43:=stops 40 [0x9916e19516e19ea0bf,0xef00a8fe2c0151faa,0x8fa2c0151f81de00be,0x52c37802a387d0200a,0xb7c40161af89916e01,0x400f3c4008b4f6c540,0x861b92df1003879e20,0x5cb066c7a821b90075,0x363d4327596e19b2c3,0xd8e1e6181363cc5343,0x6353645b9664d8f50c,0x79892b26c7ad264d8f,0x799aab26c799bbb26c,0x1b1d6c9b1c3cc1326c,0xd9622a566d8bd054,0x6e1954cb70c35e5b96,0x24a00f53bf1dc31df9,12]
set_option maxHeartbeats 0 in
theorem stopl7_43:stopL7 stopd7_43:=stopg7 (stoph 113 495 [0x7c8138fd43096c60cd,0x4943f435fb2e3cdf58,0xe6f2f3b3d7b59430fd,0xa6653b17a12101fa92,0xe509080c3f629ca6c,0x32d387ec114b1a54b5,0x9c3f7350fdc94d94cb,0x8358787f03b2f2bbae,0x9943f71914d0e5743f,0xc92e1fd81fd01fc9ad,0x70ff06750fe897261f,0xb24d1ea9529430fec9,0x61fa9af58a1fb12ea1,0x1fa8a12e9add175a72,3]) (by decide+kernel)
def stopd7_44:=stops 40 [0x52dc309296a18494b7,0x81503acb06a07bb21e,0x59b9160c10a03722c1,0xc1aa17c4006e378300,0x2dc01a397c1800b99e,0x7b06001fa6b862b3,0xf25f060032a7b061f7,0xb117003cab0d7006,0x8080246180123ed706,0x8f007b05e820075861,0x6006b860025a7b060,0x626d2dc30055535e0,0x60ab007a8613d007b,0xb70c1ea5b8613d006b,0x25b8604028246189a4,0x198e714d0d40f70c60,0x5ed039c302a07186a,0x6040132261885035c3,0x6e05b8]
set_option maxHeartbeats 0 in
theorem stopl7_44:stopL7 stopd7_44:=stopg7 (stoph 125 606 [0x5007fa3baca2eb75b5,0x42ad03fe053096a185,0x481fe9ae5d72bb2eb7,0x5bb76dd935e34c8615,0x765142d62dd9343ff2,0xab4b43dd943ff1d665,0xd7b0f58a15698fd650,0xb6ec8ac3ad5917cd0e,0x955c5f36986a42d72e,0x5bd5997d59b6ce3d65,0x4001574612d6dc555d,0x2008aba3094a8c2a80,0xd185b6efac5cbeac8a,0x8040aef288026a2c29,0x20181e0f8]) (by decide+kernel)
def stopd7_45:=stops 40 [0x7a860498f30dc0a7,0x6e4d0352dc7b060d1,0x160c7a603726818344,0x18100dc9905a8601b9,0x8800dc8b0600737264,0x970c02a1ae1aa16e1,0x3543da5060401130d5,0x4a0c0802641aa16d28,0x188940265283003899,0x68e7b4a0c0095d3294,0xaae5b86006f27b0600,0x600713322f0c00d70c,0x7a080246180123cd70,0xa48c3100401130c1,0x38898601e8f30c08,0x1ab96e1801b69ec188,0x72c1811e6583083d43,0xfd25c307e96e1f618b,0x21e52ecb06147b860]
set_option maxHeartbeats 0 in
theorem stopl7_45:stopL7 stopd7_45:=stopg7 (stoph 117 1028 [0xe21b34e411650f6776,0xbacd9ca51430086210,0xb34eb4a69d0b95d172,0xe2f5c45b0069d99645,0x1951c757b3ba746f72,0xba1ca4196619601162,0xc8b5d0f2492733ab32,0x283e2dbb26ddf24a5a,0xb6665c08bad3f05375,0x1f6aa95d0edb32ea2d,0xd456349f2bbac03aca,0x975b46eb2ba01]) (by decide+kernel)
def stopd7_46:=stops 40 [0xd75c1961ae3cab0b7,0x30c047186245d8610b,0x6182f411d61814e3cc,0x316e184b4b70c0851d,0xbc00c5b864ed2dc2e4,0x9e96c19554b71ad0c5,0x60c1565a860ab2dc30,0x873cc306796e1879cb,0x9d0c5b860d12d43020,0xde50604798605b8f32,0x4798a686107a984862,0xa18974f10c5b8a6860,0x33e396e29a1851ee2c,0xb861992dc3021e53cc,0xf096e45e18b70cf925,0x5c1811e61b30a39c30,0xcf965bae0c70f3]
set_option maxHeartbeats 0 in
theorem stopl7_46:stopL7 stopd7_46:=stopg7 (stoph 84 1040 [0xaa34437aa6e7954c4f,0x958d185d16dd858bb7,0x3c5a48329a28b3aad5,0x8a6bad9ad4517510e,0xf760117514218ca4f0,0x6675349f2bad2e1ec1,0x94dd65940221c6d732,0x2fab26b3ae50f6e10b,0x29ba86d]) (by decide+kernel)
def stopd7_47:=stops 40 [0x42dc327796e39a18b7,0xc20e1e6181083cc37,0x4f30c17a08e30c48b3,0xf459860428e30c0861,0xb2182f4f70c6da5b86,0xc305e8a39d564316ea,0x8ca70c5465ba038625,0xdc3762dc5bc316e18a,0xf40bf2af645b862dd2,0x80469d63fa0801d655,0x95592646849401ea0a,0x91e629a24ac8f5a400,0x916e2820191c601f35,0x2c8b7040283248c9a5,0xb7e0c8a7054191c660,0x54644b80a8c8d7a8c8,0xa48c0322479d4645b,0x4019]
set_option maxHeartbeats 0 in
theorem stopl7_47:stopL7 stopd7_47:=stopg7 (stoph 147 789 [0x13220c01eeb3db6499,0x688385b169c41c2581,0xb106c3ba69064f0fb6,0x7807c33129a420e8cc,0xc188de7b220e906210,0x1e20f8687364a20982,0x82c20adeacbb88400a,0xc9c20f10825d96a210,0xb8850e5c8412eca57b,0x800f165f567535ec5c,0xd74b34c317cd108810,0xa592955c5f36987022,0x1442131f0faed87bc3,0xd3dbeb4e1eb9aeb6f5,0x6aafeb0f680cb058fa,0xea31c4eabf759c7a09,0x90108c0ff0643eb03,0xca213821314f210941,0xd9d64c9d221414fadb,0xa7d6dc42803]) (by decide+kernel)
def stopd7_48:=stops 40 [0x1a700ab67b00f4c8f3,0xf2f841ea13e01f3c9f,0xa81d608026a0858014,0x50201410ba9409f049,0xeb2c0a81d6028123ae,0xe075d0245582a020,0x381509d60381c3ac1,0x2c26c01760381bd9d6,0x136009c4bb040130a4,0x82a85d8027126c26c0,0x54144fbaa84fd4385d,0x485801bf2ee500247d,0x5436cad40177281001,0x51f449f0150e1b6080,0x1c26c15426df4ea13f,0xfa2b5004d801bf26ea,0x15095cfa2250150]
set_option maxHeartbeats 0 in
theorem stopl7_48:stopL7 stopd7_48:=stopg7 (stoph 73 1065 [0x322db97586cb38f9d2,0x2fe7fccb0069e2283b,0x2d836e69d765aa0567,0x72054f6aabb557daf3,0x7793dcc1c02c8b6da4,0xb610cb00f38f360ade,0x770aaea7008869cdf4,0x13f63d473bb054f4ba]) (by decide+kernel)
def stopd7_49:=stops 40 [0xf481200be4090150fe,0xa85d00a870fa0402a1,0x8d66a17d5095cba225,0x1cbe409a85f547d52f,0x1740aa1745aa17d50d,0x9a2b32dcacc417b50e,0x1f60801d658008588a,0xe00f6259004fa798fe,0x2af93eaba009f343e,0x91f6015849f5611fc,0x83cc01f40102cbe5c0,0x5d001d61e600e1f40,0x810048fb0dd0048fb,0x1230048db1610048db,0x3acd00247d8c0048eb,0x115623e0801d60090a,0x80197001003ac47c,8]
set_option maxHeartbeats 0 in
theorem stopl7_49:stopL7 stopd7_49:=stopg7 (stoph 109 1036 [0x88fa7aeb6b67b9edb5,0x199aeb168f4f516219,0x40f3526639ffeb162,0x710d46443404350434,0x1c1def242e9c41b19a,0x3279bc35ff1358e9c4,0x21885c13fa45a885a6,0x7cb4793d7f0c43625b,0x439043804100437192,0xc41e04110df32caa88,0xdd93dc21912d515ab3,0xaa6210dcbf54a8f276,0x104c94d73b6f288743,0x82eb27791c4a5a10e0,0x1a668da52908725c6b,0x4b7]) (by decide+kernel)
def stopd7_50:=stops 40 [0x5867820075f80400eb,0x98ee80f47982357007,0x369ea23e5f80f481a7,0xfae5f15a8e26c6fc71,0xa04205216206fcbbac,0xb0446228eb2b5105dc,0x95637efb25dca2428e,0xe9847f0df8a2ac60df,0x422a52fa568847b4a0,0x117e35215a5b98a45f,0xbd3150bec46071ee62,0xc6e9630b0722a56e60,0xc7d878ac1c6b85d981,0xf4c522f0c522f4c121,0xe6151faac63e985632,0x872f429cc0569ea14,0xa3f55947d30aca5e98,0x6a4c2]
set_option maxHeartbeats 0 in
theorem stopl7_50:stopL7 stopd7_50:=stopg7 (stoph 46 904 [0x4e20a1a8a4a27b664d,0x1910ec0e9779881c6b,0xf22191652974fac43a,0x193fe88784af621e12,0x895cc322507cf537d6,0x1b8749bb328]) (by decide+kernel)
def stopd7_51:=stops 40 [0x52602b4f51a930d8fd,0xf374c3ed97a62117a3,0xe3f4394c26374c2610,0xe3f43c550e3f43bcc0,0x6c38fdc46071eb88c0,0x58391d6c15a38fd0f1,0xd64c0e3f4c542f4c36,0x723262a13a62a0e374,0x1f86131c1c8c823098,0x56e60fd3150bc31513,0x391d0f130b0722a1e2,0x5e982438f90f10bb30,0x8387c960460f930226,0x2c6161ea68b183d4b1,0x52f42ecc13a17660bd,0x4e6609d303325e9819,0x85b878822ecc06a978,0xc11997e082b4bb0f15,0]
set_option maxHeartbeats 0 in
theorem stopl7_51:stopL7 stopd7_51:=stopg7 (stoph 68 1085 [0x6a58337fba4024f871,0x930866facdc3b9cce9,0x542c21a7658366c2c,0x8fd864b3f62f98b009,0xcdf59bd3af310d2c21,0xb375058b83a5026eda,0x1bfbed3e937]) (by decide+kernel)
def stopd7_52:=stops 40 [0x14758c0460eb3048bb,0x8fd3c51fcc7a2ec118,0x7b9fa1de60bd0ef30a,0xe2a8bd30a931f86151,0xf208c2a3e5505697a1,0xc460b5c460bd30a8e1,0x63e5b05697a2d260b5,0x6cb0fd30d8e1f208c3,0x8f931c0ad0e1305e98,0xc26374c26387c82309,0xa6103cbd309851bae8,0x3e43c41183e4c17597,0x3d4d078983d43c4c1c,0x165e981ff2743c4c2c,0x2b4f904602b4f9306,0x4c11997a60fb4bd307,0x411304e9837d2f]
set_option maxHeartbeats 0 in
theorem stopl7_52:stopL7 stopd7_52:=stopg7 (stoph 115 1096 [0x3cfab2d2d1f55fc36,0x4c3839bb26e5e243a4,0xfd376d7ef3fdeb166e,0x26f3b2c8079cd0f9cd,0x65ac4eeaf59b6bb493,0x26866fb4fa41b556b1,0x62f8059be5321df284,0x9ffce34b6bae1c82c8,0xfd36900d9099a3bdf3,0xa9beb275bd86c6b069,0xf3a7d6e766686cfb0f,0xcfa6ec1]) (by decide+kernel)
def stopd7_53:=stops 40 [0x14748c0460e93048b9,0xe9812d2f4c7a2e4118,0x9e97861f74bd3078a5,0x97aace3e985672f4c0,0x921c7c88dd42f0c3ef,0xe14f48b60a7a45b88d,0x1808e30a7245dbf08e,0x748e2fc29c4b4b70a7,0xe3fa1261c6f681c5b8,0x871bba210e3d83a610,0x410f27ca94713e2c69,0x1f413638bb0e5a84fd,0xe36c12614390b4c487,0x36389ba87071b60aa0,0x8d66a0e3f89c471361,0x50be1e9a85d103d42e,0x9d6a15c1c3]
set_option maxHeartbeats 0 in
theorem stopl7_53:stopL7 stopd7_53:=stopg7 (stoph 71 1108 [0x2640a85c3c7a5b443,0x403cfab2a9210b2db,0x934a9ea96430e90f9c,0xbd00f2cfff9b7e1d26,0x26b9eda5e1d32f66b,0x55d8157d2dba753e04,0x5eebc5b8bf007f6561,0xa6924593af9d39]) (by decide+kernel)
def stopd7_54:=stops 40 [0x387d02a898fae150ae,0xb882f426d30e3eaa26,0xb085839153456e5b95,0xd86e921c7d9b38e27c,0xd8b0921c6d840921c7,0x3ac6121c75891921c6,0x5a47d800871964850e,0x7ac41c3e410f5883e5,0xf5530a3ac10f58a3ac,0x47a496cbb20725b2ec,0xc38414e3ccb070883d,0x5584df02ac38410a3a,0xc041d7c096cafe04e2,0x55f02455f01070eb05,0x8441d6542ad655f0f4,0xc041dbc041bd9d7c0a,0x15b4b815dc0654ae2d,0x2b6882f42af8]
set_option maxHeartbeats 0 in
theorem stopl7_54:stopL7 stopd7_54:=stopg7 (stoph 50 1116 [0xe53b6246fdb803ce96,0x6cafe2f60fe680540d,0x150b24f96bfcb47977,0x39005de59284a732c6,0x8078a4dadb174fcfd5,0xccbc053bf14b0156f9,1]) (by decide+kernel)
def stopd7_55:=stops 40 [0x90b5c1365d965498fc,0x4c7d27baa2f97024c2,0x5d131d6a931c3e812a,0x824c20521613620bb0,0xbb09b4c28eb271105d,0xcbb09b7e52edf8c26c,0x34bb09b7e72ed3e426,0x41365d8c09b2ac26c3,0x3ac26c515613738bb3,0x1263ad5bc11569890a,0xcf0498ebf00931d700,0xc29e98be044b698eb0,0x2628eb04ae25dbf48f,0xc1183976595ccbd042,0x20f5573105e9839c2e,0x1fa2d614620f5d4146,0x1f20828c41f3d028c4,0x6828c41ea14620e]
set_option maxHeartbeats 0 in
theorem stopl7_55:stopL7 stopd7_55:=stopg7 (stoph 89 1119 [0x7e7109b8076f4daeb6,0x7e815b600eadfcae7a,0xfe955aead39ad8075d,0x5a7c7647cbd4a4fa75,0x97525992617d3e629b,0xf05d7756b3556e24f6,0x5ffc8c3d5a50b8643a,0xab0a910ab29d20e6aa,0x77278b170c4c1d4500,0x221c0d73c79dde9d9,0x10f3c4]) (by decide+kernel)
def stopd7_56:=stops 40 [0x7414620fd0a310b0f5,0x33cd3ec7b0a31028fd,0x33dc10518a3acd020a,0x33dcd0518a3dcd3a0a,0x3fba0a314778a8ba0a,0x5197bd828c51fafd6,0x585ad51ea5b52a3d7b,0x1fa5ba2a3f42ad517a,0x84e4d44417aa8d444,0x12f4b2a1071392c095,0x5ea7e96546fe7eaa35,0x951c3e4b02547c9654,0xe9654b0f5345951ea5,0x42625950a3f5d16547,0x2525b508389896d408,0x84c4b08247c9605d04,0x4960fb042129345810,0x312de841f258108149,0xd165753d4d161071]
set_option maxHeartbeats 0 in
theorem stopl7_56:stopL7 stopd7_56:=stopg7 (stoph 89 1133 [0x49f2b6febfb330100,0x6c42617720e409adb1,0x6f2e01f443287cc82d,0xe9bfad2eb27e9b9bce,0xb29bfeef6500f39a6f,0xbeb95b9f0252a8e179,0x5b9cd00ca4ff71bf39,0x1090585f416209b2d0,0xa8054329b8110f39b1,0x19ec3]) (by decide+kernel)
def stopd7_57:=stops 40 [0x101fa8a9a2c1762115,0x1333e4544b083d4d16,0x24fda5d9eb922ecb12,0x2c484acfb2c48334fb,0x8bb0fb24559a2c48f3,0x890a3ac904a9762224,0xf6092334581069a625,0x2a799a0bb04799a2c1,0x124668b0214919a041,0xa7592c9604759af058,0x51d64b208ab0fb0412,0xe976aee5811d617608,0x2eb2ecb15c823ac117,0x412a75ea0412a7982,0x84292b0412a28eb2b9,0x428eb2c0bb0a4a4b02,0xe08ab2a70428eb2ed0,0xb17296e682ece1e654,0xa11ee5ca3b9a2e52dc,0x345]
set_option maxHeartbeats 0 in
theorem stopl7_57:stopL7 stopd7_57:=stopg7 (stoph 75 1145 [0x934080a8313dac742f,0xedab22f97ce66991e5,0xf927b13d965093d1c5,0xf2d03216582e18f2d2,0x7bc3d6b93e50ebcecc,0x7969cc24fd7679bc81,0xb6c984a720756d5a5a,0x2b3c2685c5cbea2e41,1]) (by decide+kernel)
def stopd7_58:=stops 40 [0xc7f3454e5b9a2dd8f5,0xa3dd5e45f5791fdfb,0x5b4423dcbc4517e5b4,0xf4b0a78a3f4bc6117e,0xfbf98fefe23f9614f2,0x60a5fbfb9be97efea3,0xd2dc5ecc36b1eeff2,0xdabd8fd595ecbe17b3,0xac5ed64052f9756247,0xc1563ec5ed5f4b70ab,0xbd822ec5eeb2c3dc5e,0x96e2f6b0b717b185b8,0xc48bb125ac5e9fe932,0xec15614758c0558eba,0x7f7fb1feb7a2eab7a2,0xac35e5f5612d2f9ff4]
set_option maxHeartbeats 0 in
theorem stopl7_58:stopL7 stopd7_58:=stopg7 (stoph 47 1137 [0x5d65120c9448218d37,0x3369e66feca2420ffe,0x21e364d1214e61874e,0x90a090e090c090c43d,0x3ab257d090c32c8748,0xc3a7235cf9b]) (by decide+kernel)
def stopd7_59:=stops 40 [0x441f882620bdad48be,0xe1f20835441f2a835,0x60d52f571ec9761aa2,0x9740835451d67b23df,0x193d55081193f7d06a,0x491f6b84123e75081,0x669f6b890bc9f6b82,0x2bf9f6b848c91f6b89,0xbff922ec92bf976b89,0xbb5c7b648fb250025d,0x464bb5c3091d67b648,0x808464e35c4851d648,0x325ad28052fa00c7f1,0xd768847bc038ee1562,0x2e85be216b2dd7682d,0xd78841c3cf1021079e,0x36c7d1778fc086e441,0x20f]
set_option maxHeartbeats 0 in
theorem stopl7_59:stopL7 stopd7_59:=stopg7 (stoph 84 1159 [0xeb50be74fce6fac1f3,0xf97480585ebff3f77f,0x7afec6f893c368afe2,0x4681cb015017a3cb3,0xa84b27ef6a5a36fcde,0x2c90403cb13d960b00,0xaf5fff39087cc032c4,0x36fdd46d3b4beb3c6,0x34f2c4d6fb174f6e9c,4]) (by decide+kernel)
def stopd7_60:=stops 40 [0xf02e8d8eb0f36c70fa,0x760ba0799d61e64665,0x6ba3dc04882ec41ae9,0xac3ce117c083cc51d6,0xac9dc41c3ac113b883,0x771101a7593bc05883,0x40950d59f45dea8be2,0x60ba0d59d6a86ace1f,0x545e8880f2ecd04417,0x778b596e616a8be1ad,0x97c1dfd0bf5481e5f0,0x3041ee0ba2a3ad5119,0x1105f8c04a842561de,0x877ac196e82aa8bd58,0xd87797a97e1de6fe5f,0xb70ef045d87782547,0xa0ef2fc3bd616e1de3,0x1a2a8bd0ef145fb]
set_option maxHeartbeats 0 in
theorem stopl7_60:stopL7 stopd7_60:=stopg7 (stoph 74 1172 [0x32da9ed8b309acb0b,0xb27fd1601a7e76972c,0x672d90459869fde7f,0x27c3b65e900d3a3634,0xf534b9cd665370cd37,0x8d35b593f79cd34dd2,0x2f3b73885989b2b33b,0xcebf443]) (by decide+kernel)
def stopd7_61:=stops 40 [0x5eac2aa2f4bdc8b4b7,0xc04a8eb5448bb16354,0x11ffd2a2ec12a14758,0x45f05caa2f60447f58,0xb784a8bea4a8be0875,0x502e8759e18efa8f0c,0x64ba0841d7a84123ef,0x14e3cf5122ec118597,0x40851d7a897411d7a8,0x65720841d7a8b94b7d,0x3acd6c416e0ba04a9d,0xb63b9ad91996fd0412,0x5df42455c0991996e6,0x40c97702e48bb2502a,0x86e88247cc0d922ec9,0xec608247584088247d,0x684123]
set_option maxHeartbeats 0 in
theorem stopl7_61:stopL7 stopd7_61:=stopg7 (stoph 136 1176 [0xb3f62f9cd27fd37976,0xc34fdafceccf3b32df,0x2fdcb86ce3c3669c5c,0xe2946cbca69bca1b07,0x9651c016794d667b45,0xf971fd289e01e76735,0x2b3f3cac4200b3b724,0x257ae94f1065cb4f4f,0x5b2debae65e7db643e,0x885ec0f9bfed41a3e6,0xffa1064f96bfcb47f2,0xc14b015027cb17b7e6,0xdf89217e593e5f28fd,0x9b2ce308bcd8aae6fc,0x32fe68804424f64]) (by decide+kernel)
def stopd7_62:=stops 40 [0x58c1821075882428eb,0x1075c00420eb183045,0xd083e433c1083afc02,0x6883cc777d083ccd7f,0x12fa07c7f81d1ffd20,0x5107d20bd2107e5282,0xd242667ce8105bd225,0xdd1792ec204374bb0d,0xdd12b2ec584374bb0,0x32eccf4917648f74bb,0x214758c0dd24759282,0x48bb197242667d06e9,0x90f922ee094917667e,0xd8998bc9761022665d,0x758998959762c22665,0x759a242667d8c24266,0xb081242f2799213314,0xbb0811232ec204334b,0x9fe48]
set_option maxHeartbeats 0 in
theorem stopl7_62:stopL7 stopd7_62:=stopg7 (stoph 194 1182 [0x4a2521ce6fae93734b,0xd573ca2ec121294e15,0xa1298a7573ca2fc2ad,0xce5d3894e739b4b2c0,0xd393f4312a0e62541,0x48693e5e0c839658b3,0x2f0425602558255025,0xa813e5afe25712c4ad,0x96bf9d9bf537895e00,0x5098c9f2f912c412c0,0x6603e6f12a49625902,0xd1b7e1e6f12d097c89,0x96809440960095413,0x25b9eba12d897896a,0x2095e095c09583225c,0x8de8e25908faee5896,0x1e59312e427cb17e0c,0x5e195212ec972c4ba1,0xe9ce549183e97b8b42,0x82f12f812ecc4d1a25,0x27aff2ecd52ee7425f,0x1be5b219b712130007,0x97a09725c099178978,0x3b7109820980097c0,0x1efab65320ec93c4c2,0x802f5d24e12fc9625d,0xc0d7f47c5e6cbbe133,0xd01501314471310130,0x26388ffc21318278bc,0x4c805e]) (by decide+kernel)
def stopd7_63:=stops 40 [0x3410248f30811848e3,0xf2ee09c9176a0248bb,0x12428eb250525d922d,0x249177056485e4fa08,0x505e5dc16921793ad4,0x2ec941897669248bb2,0xbc97619a2f25da7e92,0x2565d9217914758918,0x922ed42c90669f419a,0x648bb18b2419a79949,0x9920cd3cc62c916631,0x8334db50d2419a75c1,0xd2ec58490669b62464,0x34fb1848334eb1610c,0xacdb2419a28eb34483,0x45d8b08919762c2484,0xd4bb1611848eb50f2,0x90959f42c24851d64a,0x245d8c49212b3e4a34,0x189]
set_option maxHeartbeats 0 in
theorem stopl7_63:stopL7 stopd7_63:=stopg7 (stoph 233 1194 [0x318130c12f86589fcf,0x26502648cf70a1e3b1,0x99633c3e593c4c405e,0x71c8bc3c4cd2589980,0x26781e2f47f202a026,0xbe44d13af323f22680,0x4d431d96789a609a44,0x4c504bf191f3e84d50,0xe26582640c781c4c70,0xa70e426888e26712c5,0x2f06426b08f2cde6a3,0xba41f226b92da5f21f,0x64966fe51c1c4d80ef,0x77aa1787c814c23e13,0xc9b82227a3e6f135c9,0xf1358e44da19960530,0x2a44db0de19bc3696c,0x7e5a3c31370379bb4,0xcde26d8189bc09ba23,0x1927cb137cef15d8b,0x4e13bc5c8be5f7884e,0x9c422e97de2179bc3c,0xdf2fa241e2f3789c60,0x2f68418be5f4484df0,0x292c4dc05e27212c5f,0xc009ce3226e8273027,0x3027408e26182f2789,0x2ff2533bfb2262005,0x496cf138c1384c626f,0x417fe29062f1398131,0xe4884ea09f2c4e9005,0x27312db913a8130027,0x607c5a13b013ac3786,0x7e5b3e0e8d46f3789d,0x13b813b40]) (by decide+kernel)
def stopd7_64:=stops 40 [0xd44490959f231248b9,0xb123242566da89922e,0xac61212b3ac48c4acb,0x92f891923ec90a12b3,0xf9d6a2a48bb25f245d,0x2475923df2ac48c91e,0x24558919214758c123,0x76a2e48bb2506e5dc0,0x29c79869922ec21c91,0x35e091d66890a3acd1,0x1d97707248bbf048ab,0xb1b1245d8b8922ec94,0x1d619e48ab0cf2538e,0x28eb5052428eb25385,0x28eb1872428eb24a0e,0xc90a3afb121475c224,0x234b3ae00219f3ac59,0x20873ae0021f93ae00,0x3c0]
set_option maxHeartbeats 0 in
theorem stopl7_64:stopL7 stopd7_64:=stopg7 (stoph 206 546 [0x78027781950d2c5e6f,0x7e6f13b00c4f10f642,0x909c84b42d07c89e43,0x13d013cc1394962f73,0x9e409e009da27099,0xb684f104ee13b4c896,0x552c4e904f404b111a,0x7485aa17d7f344f50b,0x4f611ddcb278627982,0x817c5ccb2789ee16a8,0xf1709ea4b5f139c84f,0x544f964f46bfb3c93,0x13e8644f904f604c61,0xb827a02638be296a9a,0x825a827c024700e27,0xb04fa04e804ca19e26,0x4390438032c04fc04f,0xbc4fe04a604fd045d0,0xf88313fc7390be5879,0x9ebf8619681ec8a002,0x1400644cb19e28098c,0x649e4f140411f40cb8,0xa711f1f21978cf1330,0x24f37a548396bfb3c4,0x704d217c4ccb968fcb,0x46ff8fcb32c4d404b,0xd325b3c5040503318a,0xe0a0c0a0a32dbae44,0xda12d80cdc0890678a,0x900044a0a10096e32a,0x2408c89a80a1209020,0xb9027e8e88264a2850,0xcf286e83a28581b981,0x81c401ba827f011a1,28]) (by decide+kernel)
def stopd7_65:=stops 40 [0x760821c51d609064bb,0x11efc021373acd1b09,0x834ceb0426e28eb36,0x834c51d608de4bbf0,0xbb83d1ec33c10469d6,0x2ec33c10c29d65cf38,0x8254eb047de5d82587,0x451d60861e11d619e0,0xa2ac61cd8c51d60962,0x214958241b14759b18,0xa48c10748a3ac1074c,0x1471e80428ebd00a10,0x51d60a10e58a48f402,0x51d608e0451d60853c,0xf45d8ee9af96608944,0xeeac6966b17e8ab51b,0xe9474ab1dd58bf4718,0x97ead225a5ec1f8fb,0x3e119f2fe01f]
set_option maxHeartbeats 0 in
theorem stopl7_65:stopL7 stopd7_65:=stopg7 (stoph 100 1292 [0xb4ac5200b13edd9d75,0x163e56079f5679c300,0x8b22d996e5ffb328a0,0xfa8822db65b5d0b32f,0xebbea24133a1179f2e,0xefaade4c8ab82e78b2,0xc36e2b3defc9a5a7c0,0x3b0196124b5f9d9964,0x5bfcebc2e0b3cacb3f,0xa7e96e74d3e01a5b7f,0x1ac3f0cb8601]) (by decide+kernel)
def stopd7_66:=stops 40 [0x863fc208fe1867cb7,0x9a58f2dcd0d68699eb,0xb89b8e096e10e3825b,0x5b8e0c2296e1a63825,0x23f0e0ac796e38308e,0x4ea84b1fd064517f09,0x5f068d22f44f507613,0x85595a1a348bc0d1a4,0x597e97a1563fe4ec27,0x5bc299c197f0a23f05,0x9338a2be1547fd0706,0x2fa15c77cbf1df1457,0x853cbed1d8b718714f,0xf40748a3de11c097d0,0x73e3145f8748e58a3d,0x7be82028d72f1d028f,0x2cf7d01d25be80e984,0x1d3087]
set_option maxHeartbeats 0 in
theorem stopl7_66:stopL7 stopd7_66:=stopg7 (stoph 74 939 [0x69f5f3a7593f43c7eb,0xdb9b3d9fbacba8b97a,0x9e9fd143e601e21730,0x8d64d7b675671ff367,0xb37943955c5fa61d2c,0x8a264a28916c5112dd,0x52c54eda94d1628a12,0x693da8a9c5f3430c51,6]) (by decide+kernel)
def stopd7_67:=stops 15 [0x5bc23e32fc3a472cb7,0x90096fa0804b734384,0xbd8473978e8847b8e5,0xe80bd29f410846be80,0x43845fe8204be8205b,0xf9f28a2fc59c53cbf5,0x7ca29e5]
set_option maxHeartbeats 0 in
theorem stopl7_67:stopL7 stopd7_67:=stopg7 (stoph 28 1302 [0x2ca6872db04540cda7,0xb16514d172b26b32b3,0x1e9ad2862d]) (by decide+kernel)
def stop_d_7:=((((((stopd7_0 ++ stopd7_1) ++ (stopd7_2 ++ stopd7_3)) ++ ((stopd7_4 ++ stopd7_5) ++ (stopd7_6 ++ stopd7_7))) ++ (((stopd7_8 ++ stopd7_9) ++ (stopd7_10 ++ stopd7_11)) ++ ((stopd7_12 ++ stopd7_13) ++ (stopd7_14 ++ (stopd7_15 ++ stopd7_16))))) ++ ((((stopd7_17 ++ stopd7_18) ++ (stopd7_19 ++ stopd7_20)) ++ ((stopd7_21 ++ stopd7_22) ++ (stopd7_23 ++ stopd7_24))) ++ (((stopd7_25 ++ stopd7_26) ++ (stopd7_27 ++ stopd7_28)) ++ ((stopd7_29 ++ stopd7_30) ++ (stopd7_31 ++ (stopd7_32 ++ stopd7_33)))))) ++ (((((stopd7_34 ++ stopd7_35) ++ (stopd7_36 ++ stopd7_37)) ++ ((stopd7_38 ++ stopd7_39) ++ (stopd7_40 ++ stopd7_41))) ++ (((stopd7_42 ++ stopd7_43) ++ (stopd7_44 ++ stopd7_45)) ++ ((stopd7_46 ++ stopd7_47) ++ (stopd7_48 ++ (stopd7_49 ++ stopd7_50))))) ++ ((((stopd7_51 ++ stopd7_52) ++ (stopd7_53 ++ stopd7_54)) ++ ((stopd7_55 ++ stopd7_56) ++ (stopd7_57 ++ stopd7_58))) ++ (((stopd7_59 ++ stopd7_60) ++ (stopd7_61 ++ stopd7_62)) ++ ((stopd7_63 ++ stopd7_64) ++ (stopd7_65 ++ (stopd7_66 ++ stopd7_67)))))))
theorem stop_l_7:stopL7 stop_d_7:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_0 stopl7_1) (LevelN_append stopl7_2 stopl7_3)) (LevelN_append (LevelN_append stopl7_4 stopl7_5) (LevelN_append stopl7_6 stopl7_7))) (LevelN_append (LevelN_append (LevelN_append stopl7_8 stopl7_9) (LevelN_append stopl7_10 stopl7_11)) (LevelN_append (LevelN_append stopl7_12 stopl7_13) (LevelN_append stopl7_14 (LevelN_append stopl7_15 stopl7_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_17 stopl7_18) (LevelN_append stopl7_19 stopl7_20)) (LevelN_append (LevelN_append stopl7_21 stopl7_22) (LevelN_append stopl7_23 stopl7_24))) (LevelN_append (LevelN_append (LevelN_append stopl7_25 stopl7_26) (LevelN_append stopl7_27 stopl7_28)) (LevelN_append (LevelN_append stopl7_29 stopl7_30) (LevelN_append stopl7_31 (LevelN_append stopl7_32 stopl7_33)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_34 stopl7_35) (LevelN_append stopl7_36 stopl7_37)) (LevelN_append (LevelN_append stopl7_38 stopl7_39) (LevelN_append stopl7_40 stopl7_41))) (LevelN_append (LevelN_append (LevelN_append stopl7_42 stopl7_43) (LevelN_append stopl7_44 stopl7_45)) (LevelN_append (LevelN_append stopl7_46 stopl7_47) (LevelN_append stopl7_48 (LevelN_append stopl7_49 stopl7_50))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_51 stopl7_52) (LevelN_append stopl7_53 stopl7_54)) (LevelN_append (LevelN_append stopl7_55 stopl7_56) (LevelN_append stopl7_57 stopl7_58))) (LevelN_append (LevelN_append (LevelN_append stopl7_59 stopl7_60) (LevelN_append stopl7_61 stopl7_62)) (LevelN_append (LevelN_append stopl7_63 stopl7_64) (LevelN_append stopl7_65 (LevelN_append stopl7_66 stopl7_67)))))))
def stop_x_7:=toC16 stop_d_7
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_7:2695=stop_d_7.length:=by decide+kernel
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 466 466 2695 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nl:=2695) (nx:=stop_x_7) hs stop_cfg stop_l_7 stop_n_7 rfl h
def stopd8_0:=stops 40 [0x1f1f2f8224bd40d8bd,0xd207c7ea07c70f9048,0x3e5004997681f0a3f5,0x6142eca04497680a08,0x3edd20287d940a52ee,0x20f1f2e1017680a0a,0x297730f17678224bb4,0x7851f6e901e3ecf05,0xd302a4bf4015220fd4,0x85fa01090fd400121f,0xe8041cbf4814a5fcc4,0x217e822083f5008797,0xa00038fe411051df32,0x7b802612fd0006c7e,0x800323dc3202dc3200,0x40bf400281fe81916e,65]
set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 257 466 [0xb2b5c838d99635bdfd,0xbfc807d64588796109,0x4f1303b7ed124d478d,0x16d7ef1f3650a58aff,0x56d187c960ab895642,0xf93cd9de9ddb23f977,0xfcf9bb073216b1fd2d,0xcc483cdc292a2d9465,0xaaa254b4d15ff1d99f,0xf78f1f8838bf3fc502,0x87c980ad096e421697,0xed8fbb647f2bda56d1,0x8c7f8fb4b20947facf,0xc5e3e8167c878284a6,0xe913cbba04182d834f,0xb96b00811e011e30b5,0xf165ffb2f8fe5f4f55,0x2176ab8affd7616ce3,0xe2d3d5af2fe59744bd,0xb538ff3d69cbfad9c7,0xec4b31fb8eb60eed91,0xa34cc24a3a7aa075cb,0xb66bf0f630b075b705,0xdeb8da2b57e1ed77ad,0x58eceaf6b580d875b5,0x6c180b36f593daad7c,0x8b1fb17fecbf5b76fd,0xd2f676]) (by decide+kernel)
def stopd8_1:=stops 40 [0xbf001125fa00020fd,0x90003ec005297e31a0,0xea00028ff4000e1f60,0x48e2fd0182f50181c7,0x2a01c7fa01c21e7f8e,0xfa01038fd0e5405f87,0x4038fb9838bf0891c5,0xee900e3fd01c1c7d82,0xfd401e620fc402871f,0x2a2f502a107e205420,0x3e98105e93c882f50,0xa016b107eea4020fd3,0xe5009a883e5074107e,0xf501c2883f50081473,0x25ea0101127e89d882,0x820fd4031a20fd1011,0x80a53f504c106ea09,16]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 419 511 [0x7083c870828fbf788b,0x811e63d42120908400,0x642120c24aee081030,0xf6a1061a805d0f082c,0x784260422041a34296,0x2ce648210a8e84280,0xbb36f5b31641619041,0x421635ea8fcf5841c1,0xdc21902180ecd085c2,0x82d18434538ff317ac,0xe7f6ffdf7c610e010d,0x43e1a10f0cd1c21d09,0xbe1109af184401d838,0x1114f1ecf042e042c4,0x74f1e9e5f2422311e1,0xe044c044a0448128f4,0x397844404300450044,0xbc22939cbc22302190,0xdc2293ef5e2c22a19c,0x74086830e308ac269f,0xf4c21e091611586108,0x84585397c908a847c3,0x10f810d9addd3a3d1,0xc3308b4a741977e112,0xf08940880087020845,0x8447e681ad62c83cc7,0x30022f022625ebf208,0x907611886fa1171cc2,0x3c3fdfb93e8be7d611,0x8e2423301e1fef5ec8,0x11a8672f69c2340af2,0x8e0f79c2370d1611b0,0x1ebc23b3d08e808e40,0x85429f8ce44b30ff6,0x7f7ef1847c047a0478,0xd29c9b823f29f727df,0xf7090809040900f69c,0x16446c1249e7f6ffd,0x9e9202c81219ecfe01,0x1c1c244359a120011f,0xe93fb7f9ab0a0914f6,0x1cd27c97b5c5846a33,0xac2470d661231eab2a,0x9240920bfd614dffb,0xcbfd6141251afef1f3,0x8f1f09309fc9f75092,0x93fd934ffd0934d7f7,0x940093c35db41271e,0xa66b66129012898d3f,0x930092408745dde84,0xbd0900095809540950,0x27048c1a11e011a0bb,0x4ae04560424124b9,0x5855ffe84b404b204b,0xc21e0584b82384b66b,0x425f01c25e21c25d3e,0x101e1fef5098009502,0x21c2623ef50980f426,0x50d09542426401c263,0x84b67deb8c2660ec26,0x813008c25629c7f9fb,0x13400f0ff6133]) (by decide+kernel)
def stopd8_2:=stops 40 [0xf220294bd4020294dd,0x107ea01070f9048041,0xa8041fa804583f4620,0xa010b0fd348041fa10,0x1fae90083f50089c7e,0x89a97680f9cbb40205,0x609a97626a1125d9c2,0x74804d4fb1350a52ee,0x7649a80bb4026a28fb,0x94bb9828e5d8a38449,0x8a3edd201473ec51c2,0x3b045dcc3852fd00a3,0x2dcd09d96e27670bb1,0x2f8b28feb223789dac,0xd97e3fe2f8ff8fe2ca,0x981125f89d8a2fdd09,0x5251fc224294bf]
set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 287 608 [0xec26a0df42693ef56,0x3a9d7f11a8de62c26b,0x5fedfc1e3fc46a47ca,0x694e13617feb99e6e5,0x26a356613292123c13,0x1378dca09b8c6e0a34,0x310bbfc27102701c14,0x71fecc8c48b93f2ee2,0x1c2f5db942fcff038f,0x309ac099c661331012,0x4dc1309ccf42721376,0x9a13a848b37584e80,0x2827802773184ec6bf,0x9f075b337fbbfc9b8,0x7ab325c3ac5ea2c279,0x9a13d0a116dcac70ff,0xf8f106b5f5b37fc6ec,0x72902c1d093e2dc0e2,0xbfce309bcd426819b3,0x7b1e046391c27b0cf5,0x3f813f013e813e14c2,0x96ff9850205001bd61,0x122fc1411ecbf99bd6,0x895c96e0a0c0a04e6d,0x76915e0a14d71c2841,0x2880287028621f0a10,0x28c7dd851223f9d6ac,0x63f0a2cd71fcbe7f0a,0xc4a29c14292f0a30f,0x1c051a12e54963e145,0x291198520051e2bc85,0x4a0149847adfe42920,0xddf6851c10e0a54661,0x90a5cb71fc214b177a,0xbbc293028f10a56e3f,0x14ad0a60e51e14b90f,0x4b90f8532052805202,0x148814d84f829a11e1,0xf429c2d674f9ea14a8,0x9e7c1d614e96f947cd,0x1ac2982d0a580a48d7,0xc4e0a7cc0e848f414f,0x5a1500efb0]) (by decide+kernel)
def stopd8_3:=stops 40 [0xee1747f85b1fe1647f,0x224bf381125d820892,0xfa085f2fc224517ee8,0x451df30634bf4049e5,0x8ff0c63fc308fe8063,0x222fa088ff0ce3fc32,0x31b1fab262fac98fe8,0x7d88261ef30294bf41,0x34b74130434f7d880b,0x8197e8260819fe804,0xf4130e1f60904c3ed0,0xc985bec985fa09828f,0xde608697fb077d83fe,0x530bb982065fcc10d2,0x1930bf9870bb0]
set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 305 673 [0x3310f2ab8689b726d5,0xcd93ccdde5734ae70d,0xf5bcf3209b1b601647,0x2fa7ab3d64130a7ca5,0x266d1fcae2ffd97c7f,0xe4d806d87d44a8031e,0xc7ef5ad79ddecbe31,0x45f3c9be7937c9b470,0x72d7af049663f6462f,0x1b4ce251ec1a70fea4,0x9f3086671875ddb23d,0x1ccba975deb6e02a79,0x50eb6d6c41b5f54e15,0xbb1e9f29e67d77acee,0xcde6647561f49ed56c,0x7eb6e02a398f6b20a3,0xbeb56478fe9748ebd9,0x2da2c4d18a009066f1,0x707d60c749833b8e04,0x5733ed661674f99929,0x56bbd81f95add6dd05,0x2a2175d0b3191b088a,0x545ff461c7c41f67f1,0x6623794b0f93cc6d80,0x17793bc9156c068c14,0xb1e3c4d130a053f5ad,0xc8f5aafb46de0cbc84,0xe957cd64742278e3bb,0x4aef1d216d8f76cee8,0xb63a42cd7474a47981,0x4a9fbf67727d2ceab9,0xacee092e29d2ddb49,0xc3fc96aef910cc4953,0x3163ff7ed23a696634,0x9cb32a5542438b75db,0x63095eb5a5c]) (by decide+kernel)
def stopd8_4:=stops 40 [0xa617e10b309f9960bf,0x517f31613f31617e6,0x3f93c9c2ec9e411773,0x9279fe80c0529fb0d2,0x14a7dc35a02fd0052,0x414a7fa03814a7d824,0x2ee1b47f3014a5ea01,0x42949f3814a5d820a5,0x8deb2a3fac0a527c21,0xe35670bb043565d93b,0x992ed0122ec6ac517,0xfb180901d61323da0,0xa3ac1209c7d9a048,0x1ed017997683d17609,0x32fe0202fd47c7f2f3,0xa423fa026]
set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 238 706 [0x7682d21b1f2cb93693,0xc0e385a6306590563c,0x723811bcaef20216a1,0xe1dc432d3cdb202166,0x52916bb7f90b50e42c,0x8ff327dc1c2d53ee1f,0xb5cf7185ac128d1f53,0xd71fe767b59ce0b540,0xc163a41451ad5bc52f,0xfb98fe538a2416b016,0xb5cd720228514eafd6,0x5279fbee612d79dae0,0xe7f75bc531a0b646fc,0x7fcaa16d0c12e6485c,0x2b63ff36f85b63be3f,0x5fe16d8ef4f38eef2c,0x82de17f0b743ed05b8,0x2df02d902cc2b715e,0x102d83c357b5bfc2e0,0x20b8c0b888a548482e,0x1738173017281720f5,0x5d405d205d012a8ae4,0x59a05d054e6e905d60,0x569c17481768685d80,0x21a8b82f002ef02ee2,0x4c282f225fa85d405e,0xd05ec05ea05e805e6,0xa2516a16f876a0bdc8,0x2a175817094f8ed530,0x682db19859c6a83987,0x30b3ca5cffdd85de40,0xb53feffae7c17fe8f7,0xee9fd693a6df7fd732,0x2d125f9e78fe85f04,0xe4de3dbac2ec2ec2f9,0x4de264faedbb]) (by decide+kernel)
def stopd8_5:=stops 40 [0xfe8034cbd3410a80f7,0x900a3fcd3a407fa938,0x5597a82917de1017e6,0x3fa09cb0f75231fd00,0x8270a3fc33d017f0de,0xfd007a97ee9007a9fe,0x2e901fe6ca3fa03652,0xa08428ff748051de2a,0x762f5076147ea0845f,0xa0117147fa948a2fd0,0xb8fe8045cbf117145f,0x2277c5e8b3a0147f88,0xc2dc414e17620a08bb,0x68414b7105b05b8828,0x1c47f2e31fc415616e,0x105145fba1052fe]
set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 280 762 [0xf5e86cf35da3c7f9eb,0xa6ddcbf3d72e85ded8,0xcbf032a3cbd8ff300c,0x8aeec32ece5e42a47,0xdd5eaacdcf2b929639,0xd4b299a8e53d76af1d,0x510dd83e4abc9bc720,0x61676aad2f20963fcf,0xb6672f8c56b4dbd777,0xc43cf317af1cda6d36,0x425532f9c973ee7acb,0x89c431feb6c94bf5f3,0xc7fad8dd9b6d2f676f,0xb639b48a6f4397f079,0x7c9b166e243147f8e9,0x32e28fcdd9358c32f6,0xd21cceff67e97808e3,0xb5e34351fe90a375db,0x6f59751aceff73e9aa,0x2f1090eb6ce3f9797f,0x28fe52fe5fe1b71fb3,0x906b1e5e45af5b834d,0xd2152f2fd775bf3d1f,0xe3f9797e6aab686a8f,0x65a6d4be3fa6d5396e,0x81ff7828eddc4b9db3,0x55640938b365798bda,0xe3ed26b7268c5df6a0,0x3720f0eef60c056d56,0x3e582d8d1f35dd930d,0x57310b5be593402d6b,0x84c36b3e5c36169]) (by decide+kernel)
def stopd8_6:=stops 40 [0x5e8898b697c1cef8bd,0xf0e63fa958fe1ce2da,0xca0b69770ee3fc3a8f,0x38bf002da5f9e16d2e,0x9c16d2ec10b69762da,0xf17a2da28bf742da5f,0x8791fdf17c8a3bc37d,0xbe4bf87d1fe1ec7f,0xec418ff1023fc3f8fe,0x1697c5be27c5ba87c5,0xfb04f9b1f6372f8bf,0xeaa6c5f2a6c5fbe6c7,0xfe26c5be26c5fa86c5,0x62dc5a5b17f8877c43,0x1b96c5f8b4b]
set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 167 789 [0x5e86193e9d6b3bf1fd,0x5965b547d9807955d0,0xeda9be403aecb6be80,0x6ceb6f71b32c6d3f75,0x44261af506ccd68bd2,0x908ec8351267552500,0xb0ff64facb43b06dea,0xff79e5cd0fd97e32ff,0x635a2192c1f65665a5,0x32b0faeffb95bd9599,0x1b10ddff6d3aa54031,0x8cb0fcb5b3e28caccb,0xe1b5a319277b5b4026,0xcb40aa452be4389fac,0x89357e1e97790e35de,0x57a5f598872c55ff59,0xd6c246]) (by decide+kernel)
def stopd8_7:=stops 40 [0x52d8bf6c78bb28d8bb,0x8717f11b17ed9217e1,0x8e17609b17659b17ad,0x9b17edac17e31b17ed,0xc1176d8517ed9617e6,0x17b10a3fa0f9c2ed07,0x3e1533ee21df17e61f,0x561532fdf1c1533ec1,0x48fe6054cbdac2a65f,0x7e7854cbb282a65dc4,0x2a65d801532fd20a99,0xfcb15497a7054cbb04,0xd822a92ee2346f88b1,0xdf17655228bf2a9385,0x7451f1f658a3e3e424]
set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 233 800 [0x6406567d864831333a,0x6853c26790d5867406,0x99e17de30d08243412,0x33032c21c325183430,0xa204b20fc86ac33b03,0xd748593e93e878fc61,0xb33ca9a5064fa19a01,0xcd4a64b30ff7e872f,0x1a1076afbfa1a284a3,0xc1a761a29af1921a20,0xca1a481a404868e068,0x1cd4bbf0c9c36c34c1,0x67c684336032f032d3,0x7ea7a07e43402bb4a8,0x3f868c53e30d289a97,0x9e906984b5da0d2cc6,0xca03fe804c2fbf0d34,0x819b88f865c4b8c7f0,0x47058fea7aaf12a19f,0xd2c243303d0d38643,0x6907dc3cb4cd37965,0xcc49ad63e7b5e869e,0x5a4e19c92d42990d24,0xd44643500da7e8698,0x3fb3a86a077e1face3,0x3f43523de61a901a88,0x11e4fe4d2dfd2cb9f,0x837fdf86a60691a4a5,0xf277eab8f9cfe3f86a,0xf32eff9543551e644,0x13bd78ad8ffcdbe1ab,0x1a081ab0ef4f38e5ab,0xe7cb21a10]) (by decide+kernel)
def stopd8_8:=stops 40 [0x3c7cb87c5d947c28fb,0xc7851f6e9f1e3ecb3e,0xbf1077c5f807c90fe7,0xc38fe88f851def843c,0x1803e3dd4007c7e807,0xf8b700c9f1ee19f16e,0x7d9600f8fda0f8bf64,0x871fa01f1c3ec1007c,0x2cf871fa1caf8bf30f,0x3f1f1c1c7d827c38fb,0x3e4b051be3f0b089be,0xcf8f52cf8e1f25813e,0xe8b3e3f4b3e587a9a2,0xf8eb7c48bb2cf851fa,0x9f4e3ecd027c7d8c04,0xc7ff4f8bb04f851d60,0x5cbe2f623]
set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 184 855 [0x45929d3d29f1736679,0x28316cf30c59664b73,0xa375de99f43d7f7eda,0xc3d7e3675fd872fd04,0x43810ddf4c965a1dbe,0x671eb6c0da2c7e661c,0x66c656931087f64d5f,0x707dfe38707f593af6,0x475d087f6596008864,0xccd9a64b30ff7e878e,0x9777e19de241fd7d3b,0x62739588d11e1fd964,0x673956d62139ca9de5,0x10eb293ebc737d9752,0x125c73a5b4d4ae5401,0x61e358e72b87a464c8,0xac35459d58dadd160b,0xd67b3703aacd26c749,0x34a266961c8cf3347,0x7d549f345daa871d86,0x13f]) (by decide+kernel)
def stopd8_9:=stops 40 [0x488fef898cbf80f8bf,0xf3410af8f71ad7c5ec,0xf851fe69d3e3fd4bc7,0x3e2f90847ff0f8bf34,0xfdf4e587b855be2f69,0xd3851fe19ef8bf8931,0x7c7fbe0f52fd4b47f7,0x88a2fdd3e14778a8ba,0xe2fc8047f201145fa9,0x40932ec59df0a3fe13,0x9771024cab093485d8,0x931c5dca0932ec0049,0x2ecb04997612698bb0,0x824cbb093105dae093,0x5d913942ec24e71766,0x50e1cbb27b28]
set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 177 779 [0x327eeb0da027ecbb13,0x86e206e06b0dc027e9,0x958dd72ecda50da477,0x86d632cd990da80d94,0x9eb130d3c627eaa4f1,0x5b78c36c15f59161b8,0xa1d08835b29f6854cf,0x986266aceb661890cf,0x2fd90db4e79facb889,0x86dc3354ae49c37225,0x2fc1d50dcca7cea05e,0xf2eb54a3435c035703,0xe436f2d86ba7dfa197,0x711c3760375037429f,0x37a03792dfe4378037,0x1bd80ec220fa1d3bcc,0xf01be80f8682321be0,0xe00dd075553e1bf81b,0x90e00c68f43a0de40d,0xe2741c101c094dab7f,0xcc38311a3e9b5cdbfc,0x9ce6f41c301c281c21,0x3fe1c481c401a081c3,0xde889d27491eff951,0x30e28461c181c012a2,0x14f]) (by decide+kernel)
def stopd8_10:=stops 40 [0xa92820fb0015250fb,0x3cc20c2879840050fa,0x8b0f33410a1e610a58,0x84d90285db42855842,0x87d94444d94445d902,0x9ca17610a0a3edd042,0xbb0b5285d9408d2ec3,0x5121f61d650bb29b8,0xe8a241c7d802890fa0,0x90fb5c5121f6513243,0x120a3edd14487d9410,0x50bb155285ca998f65,0x1410b3cd08ca176562,0xbb18f285d86f942ecd,0x2143eca0e29762fa50,0x638650bb885041f602,0x274a17]
set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 170 906 [0xeae34cb71390a6020c,0x40d8695e3b4620418a,0xc61a752b40aba7e9f6,0x98a855e3c61fe7d21e,0x10f625176beeab926f,0xb5f7628f5710905424,0x1a589e6c8f640b1293,0xa8ec2533f4b6849e7a,0x253855ee051a582af4,0xe78e2578f552570f69,0x55b010612cbb8f4b63,0x72da2b3808321f649a,0x2dc2d4810630106077,0x69fa2559e99966524d,0x4d24f36269f9ad2b6a,0xb7c5ff37cd20110d3e,0x323795aca51b57679b,0x8aded8d1f6f6dccbb9,0x27992416dcffde]) (by decide+kernel)
def stopd8_11:=stops 40 [0x426c30ca17613a509b,0xa0e3e80141c7d8619,0x8fb5050bb5000a1f60,0x287d802fb287d8028d,0x618a176180143cc300,0x91f600a0469f618a16,0x9464598028c8f30051,0xe8014a07d80107287d,0x90fb2c00a1f7280143,0x80143ec014cc7d8029,0xd8c0050fb005041f6b,0x36c2140143ec014b07,0x61f6680143ec214014,0x149c7d8028b0db0051,0xb005051f6e80143ec0,0x141c7d941732ee2547,0x60a17660a0e3e4c]
set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 328 945 [0xb926f95726df4926f9,0xb6b4e0889e6d4b121a,0xb03b43b7d91e9c713a,0xb1a3d5e9c3e47b0844,0xb12489c213aec35674,0xf560db5c649a0fcb43,0x4cb43b7d924c26634,0x43a43db2c4cce3271,0xbbe129924e737e5788,0xe25c1c8eafc3eec968,0x30e649030123dafd93,0x6e8bcea857db3386a6,0x68e24983d42c16c411,0xaa854383ebfa61f279,0x42df9d746273b1547b,0x89d0d461f643e98a05,0x74be2086578b752ccb,0xbc1e5f8c7368a9b1d8,0x3f6b0f779dd2552d19,0xa9612bd6ee634ae7b9,0xb2bb53d79b2d4d3fa4,0x33ab257d59d5919e47,0x9c5eb56463b1a9ebc9,0x6689f5a931a4b753d7,0xd7995ed589b7b6a4b6,0x6ab8977cd913494efb,0x3efb5bc4e4e968f57a,0x38f5cd9136f0770c39,0xa96e76b98937d1be93,0x38f4aae3bd4c9976f9,0x37121f8ed6ba94dc4d,0xe78ed6f8f727ea5a1e,0x34ae67a9d59a4f727e,0xd2b98e67d82aa75676,0x5df73a49e74d3cf98d,0xed493af9bf9fc90e92,0x426ad]) (by decide+kernel)
def stopd8_12:=stops 40 [0xbb11b2838f93050b9,0x2838fb289871f414e5,0x214a0e36ca081c7d96,0x285dc4b8f65160e36c,0xdba2898fbe050ab0e1,0x107c889942eca26147,0xc5161e668b143ccb14,0x2ec444a17617650bb2,0x2c50fb2812a5d940fd,0xd8fb942e8b14147dba,0x4a17650654ba2832a5,0xcd14c879a13942ed09,0x50bb2d7285d941992e,0xbab143ec9cca17645e,0x50ba5d58a1f558a176,0x50354ba5c50354faac,0x5c5041f2]
set_option maxHeartbeats 0 in
theorem stopl8_12:stopL8 stopd8_12:=stopg8 (stoph 150 898 [0xa43ef090fb866fe7f,0x20fc40fc00ec4570ea,0x39934d2df936a2e6d4,0x96a1132c3ed29a43e1,0xdfcd5c937c87e473a6,0x38d0f88b115bef95ce,0x21fb01fa81fa01f990,0x4b57885ced5d587ee5,0xc147a0fe40fe0a75c6,0x4261fd90f4921fd01f,0xf4a61fd04930ff00fe,0x87f850695e9564e90f,0x69f9252bae907fc534,0xa7e1d4ae90f8c0ffc2,0xb79ba43ff29fe715a,0xccd880273570f90100,0x3abfdc3f3626f65493,0xd36b2e76b2e61d4848,0x201820114dae9af744,0x83556840429be112ae,0x1010269974880]) (by decide+kernel)
def stopd8_13:=stops 40 [0xfb2821b1f650464bb,0x105fe7d94545d94542,0x3ef5142ef514107d94,0x3ec5aca083eca08095,0x41f7d0a083eca08209,0x94107d941160fb1850,0x5042c3ecd14107d842,0x7dba2820fb282271f6,0x9285d9412d2eca0814,0x9765098cbb8050bb0b,0x8528798d6942eca0d7,0x65034cbb087285d9a0,0xe942e868c7b345271e,0x285dd2285d52285d89,0x293961e615650b90ab,0x52ec6c4a1762e250bb,0x16f285d940f]
set_option maxHeartbeats 0 in
theorem stopl8_13:stopL8 stopd8_13:=stopg8 (stoph 232 951 [0x6de203020286b132e9,0x492ea5e12987324ba2,0xa257f5bfeddd44b3f6,0x1f704ba270541f98ef,0xc5112c83f21fdc3b7e,0xf403ba342ef25dd82a,0x9040804070997f78c3,0xddc90fd45710243440,0xbe9a49c7c881459681,0x3102c349eaae20586d,0x987ec121fb97f88186,0x1efb4aecdbefb4af2f,0x81a13b213b8a5d829,0x91040aed081e3b881c,0x5220402051f64cba4,0x7041209bff9882207f,0xabcba43f903fc1dc3f,0x5963eaecd364297cf9,0xe629f260f2ec84ed2b,0x207948820130f9ca43,0x104c0fa0e6ae97ade4,0xc3e9040f03e6291050,0xa4415040809877e524,0x3ec4420b14882a73fb,0x4ad5f3a5d13cf3bbe4,0xd423e1060105ca7eb3,0x1103fb03f23987d807,0x64ac9a7eb84ac41904,0x53f832564f91773270,0x3f739931048e64f917,0xfb9cc3eb29fa652b24,0xd1487f80832082c521,0x39f3cd220d9ccdd220,0xa441c]) (by decide+kernel)
def stopd8_14:=stops 40 [0x8a17708a1762a250bb,0x42ec2382ec59ca177d,0x82edc002edc442adc2,0x82edc262edc0e2ee53,0x5dae705d96705d8bbb,0x38ee0bb295705db810,0x4e2ecd382edc170976,0x1e61001e3e9c0a2adc,0x43c559a0878f3087ac,0xe445d903c4d903c5db,0xa3edd043c7d9e444d9,0xe08d2ec39cf17610f0,0x78bb3db8bb0b53c5d9,0x3c90fa007921f61d6,0x98f243e8f241c7d8]
set_option maxHeartbeats 0 in
theorem stopl8_14:stopL8 stopd8_14:=stopg8 (stoph 266 1053 [0x52b8d3898e838f26e9,0x37ccbe7df8825682e6,0x3773d4cd46c73351fa,0xb3e9f8d26e99bce6a9,0xc7967c51e3cb2b468f,0x51478265a31e59ec8f,0x7e5bcd4adac318ec8b,0x8d91e438129de720f0,0x1ee533f96f4945d46d,0xfddae59e0fc2ae7905,0x1c7645cf22a5c4d8e8,0x622f6dfdb96e513487,0xa28d9fcb3062e1db94,0x1c0b46287a6ee936fe,0xa3f56a755cb798ac2d,0x8fc3d5a41cabbcd57f,0x97e6dccf6f350bbfe,0xb7a48229d11bd595ef,0x6fe49f71eb962fcc83,0x4799bf33d0f20aa754,0x533db9e59e479a772c,0xccf9b77ae90753bab3,0x2314366a23c83b1f47,0x51069f67c62f389740,0x6e1ff5557f110bee2e,0xe2176bf625ff3baf92,0x90c51f1260f3bafc51,0x859ed4c5e67fd94d21,0xf57ed0167c7e01548b,0xa4810663b2b01cce63,0x3acee3d8368fc4b]) (by decide+kernel)
def stopd8_15:=stops 40 [0x3ec41e487dae3c90fb,0xe78bb3c9051f6e8f24,0xd8be9e2ec63cf1761b,0x3c7d808878fb1c53c5,0x9d3c5d8e19e2ee208,0xe26c30cf17613a789b,0xf0e3e801e1c7d8619,0x8fb5078bb5000f1f60,0x1e3cc3003c7d806c7,0x69f618f16618f17618,0xe78fb00c8f1e600f04,0x3c7d00a078fb0020,0xb0198f1f65801e3ee5,0x83ec0083c7dae0078f,0x3d38fb3400f1f600f5,0x600f0a3edd003c7d80,0x60f0e3ecf0b997]
set_option maxHeartbeats 0 in
theorem stopl8_15:stopL8 stopd8_15:=stopg8 (stoph 185 1144 [0xe63a22e4dcbe696a16,0x59c80f000e67333a9f,0x97d7ffdc98397c1e03,0x710edec49b24d9241,0x8756d06219dc480f83,0xe9e3dc247981e31fb6,0x5134f807c3dd58d1e8,0x3f78c93fc1f9687658,0x76d745674eb63c9666,0x3b821d9e0fafcc72ce,0xb66407b19d10e07424,0x407b1d6c7b12e8aeef,0x3d863aef57e1eedee6,0x35fc5d5bcc3a312dc0,0x17e87aff1701263aeb,0x9d68b203b977810cb7,0xd6364e6406b38263,0x6c2cab8b1f1c0f04c7,0xe8fc795e272f4ba0e8,0x7bc4a3838bc84cf128,0x650920358e12fccbce,0x3590131d93999]) (by decide+kernel)
def stopd8_16:=stops 40 [0x3c5c983c5d983c38f9,0xa73c5d88d9e1c7c98,0x3ecb1e1c7da63c38fa,0x81e2ac384f17620f0e,0xbb4c7851f6e931e3ef,0xc78f32c20f1f222678,0x622278bb0bb3c5d9a2,0x3c7d9e0952ecf07e97,0x664f17658f0a3edd16,0x8bb22f3c5d96b9e2ec,0xac78bb5d58f1f64e67,0x8fb3c2325dae1078f9,0x51e2ed5083c7d886c7,0xa9f7a8f177a841e3ed,0xf1f620824f1f620f04,0x83c7d883d60fbe820,0x20f4e3ecd]
set_option maxHeartbeats 0 in
theorem stopl8_16:stopL8 stopd8_16:=stopg8 (stoph 145 1149 [0x84a3097dd3fb7e1f36,0x89483de9fdbfa4570c,0xc129800f0c98225284,0x5094609404ff48a129,0xf01ac12a067f3279a4,0x53958f63df421779d6,0x3008c12ac12a812a42,0xa09582fe1712b0251e,0x2ebb95d312b4249895,0xe44b004af395bc2570,0x2a1fb25677e0bd356f,0x898f121c255f4b265d,0x5d2d9571128e0e2e25,0xb269144f83c392ae25,0x4fb484a92924483a3f,0x1fdc3cfe2520ae253c,0x7f18954091612c83f2,0x59f64fe31717d2f4b2,0x2c5d1f0ba4ec7e3e25,0xe9945d6ffbd09641ff,0x25604fd20a5fd]) (by decide+kernel)
def stopd8_17:=stops 40 [0x2ec41e147dba1078fb,0x3d38f30d33c5d8439e,0x7636278bb1713c5d9a,0x13c5d8b79e2ecf07a9,0x78bbec78bb8478bb15,0x70fe16a3f8468fe2ce,0x90be0090bf0eb1ff,0x4e00bf4c90be4838bf,0x3f913882f489c717e4,0xf8ff13a3fc4d8ff132,0x3e4f600bf27b085bc4,0x10e3f93d8e27c9ec01,0x5c47f8a11fc9ec417e,0xc713e00e1c9f8a31fc,0x5971dce1]
set_option maxHeartbeats 0 in
theorem stopl8_17:stopL8 stopd8_17:=stopg8 (stoph 135 1202 [0x993f2f984c7f811c4b,0x7c0f61a023847b35bb,0xa55941c79a5d33abfa,0x2f026783c7cff291d3,0x388af2b6a3cf3e7f95,0x5e37cf3f2a474d340f,0x900d62b8d38ab8838d,0xc9b978fc3e97cafab1,0xbe5851fec4ff1cac55,0x9462fd33ff9f080461,0x871726d5143c08e01f,0xf649745dd92e810613,0xed88808f0567408f21,0x5448bb7bee3a64fdd6,0xd507d5249b3b3f69d3,0xad516d67143c5559]) (by decide+kernel)
def stopd8_18:=stops 40 [0x7ea000549fe10e00bf,0x92dc3000a93dd40549,0xf4c05497e8523f860a,0x28fe14e1525b980a92,0x92fe29c7fe015257c5,0xfd6647f599105fd60a,0x242bc200487f054aa2,0x222fc82427c8242fda,0xe5b842052dd22227d2,0xc13716e16a10b70824,0x879840490f3080121e,0x9051eee82243dc21c4,0xf8208797e1041cbf08,0x10f7083221ce100443,0x4f90884f90885f9a09,0x2441477c444]
set_option maxHeartbeats 0 in
theorem stopl8_18:stopL8 stopd8_18:=stopg8 (stoph 125 1214 [0x7d1656769c3023cb45,0x2690c4c03db11233b2,0x960d9f9e9023c1304,0x204c309c5130874083,0x4c304c4008f1d744c,0x3131c1318544c504c3,0xf56a8994099209901,0x13347b1330132c27cf,0x328131c1318744cb15,0x4cf1913380c9132c1,0x99e099809906d884d0,0xd21916f62680a89a20,0x4d305140551ec4d104,0xd504c61d01a41350a4,0xae09ac2bf8a144d604,0xbafdb89b073d5f2909,0x775f1364b71626a16b,0x9604db04da29c4d405,0x200aa2bff2137067c0,0x9b]) (by decide+kernel)
def stopd8_19:=stops 40 [0x2dc206007b840038fe,0xa497e100323dc206,0xff080041cff1491fc,0x202007d84a05f84014,0xf7083001ee1001c3ec,0x2c3dcd04007b840160,0xf6800bf080161ae100,0xf0088bf20009f6800a,0x147fba0800ff00889,0x801b1fc114003f820,0x3f8206007b040c00fe,0x49fc100323d820008d,0x1492f800a497c1000a,0x200a07f040020e7f04,0xfe080331fc582003f8,0x803e8200107f2e0800,0x2000bf3e82050]
set_option maxHeartbeats 0 in
theorem stopl8_19:stopL8 stopd8_19:=stopg8 (stoph 319 1245 [0x52b0a3110dad4b12e6,0xb2d5f87a845e098e20,0x3dabf0f6bb8db6ed0f,0x81dc23e68c6db78ddf,0xad8938ac0498eac889,0x93e7b67e297a925c4f,0x5adf2b2ae4b85b61ab,0x221e093e01a4601541,0x5661d17622c62a7980,0xc682bb99d5d93324d8,0xa24bba28d2f08581c2,0x770e799bbb6c2ef9ec,0x92e269f93f3abb2260,0x6f50d05d0f14e732cf,0x138947aa578df21ea7,0x99ce47cc29ce76d88b,0x44b3e638e723ea7cdb,0xab9be80e863f14a979,0xb349ae16db3a6eef6c,0x1934f1e98c65eef032,0xb83c630f1023c8f209,0x9dbb2f1958975b1e4c,0x8bb8f9721cc8c5b9d2,0xd18c6df347d6518cb1,0xc293bb2f2b8568c502,0xe87908b9b80ee25f3a,0x2bac4c5466ba5d3727,0x7526b8e76de75a24ec,0x1259f37c77a5d67475,0xbc2ca2cacabcbbd8ad,0xfa4f71fe6971596572,0x691b1e48bcac4bad8,0x18069095757c141d4c,0x37312ea3da30fc4083,0x345]) (by decide+kernel)
def stopd8_20:=stops 40 [0x3d8200387d040400fa,0x800fe0802c1ec10600,0x1002c3d8d04007b1a0,0x77046800fe080271fc,0x3f820014b3b823400,0xd600be084001bc1080,0xf040088de080111fc4,0xd04007f00444f00445,0x71fa10017c1000a3f9,0x8389bcf70860bd0860,0x7f1bb1c5f841db8f70,0x2021c7d872842fc6ec,0xf7083071ee10e0e3ec,0xe3dcd041c7b84b038,0xf6838af08b071ae116,0xa44389f20389f2038b,0x40498f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_20:stopL8 stopd8_20:=stopg8 (stoph 357 1295 [0xa7c23145240069256,0x4e2070ae8a9a3d80d2,0x5205511ec550054f05,0x5806905541d154c945,0x558155416072314949,0x45591961560155c7b1,0x60ab40a9c0a2a218f7,0x4028abc0aba0ab80ab,0x29da365855f25f3a29,0x8ac20ac00a2a502a29,0x90158c1588971f2ec2,0x1554153c152c151815,0x85680567056605651d,0xa87455f05690591caf,0x2a0515b003b815ac15,0x41454709ca8e5da1c5,0x414ac14a815b82715b,0xae93b855605501d01a,0x535052c29ab8a2b002,0x415c015bcf8d128f54,0x682b290fd2e15c4157,0xa71e524515c8478a2b,0x2b982b31c1a24514b4,0x823159c59d2ba4bb2e,0xa29d829c82948e8ae,0xea0a5c0a740ae80a52,0x93ce8aee0a740aec0a,0x574056e05682914bc,0x3a45740579056e0578,0x20e5512cf8a6c0a605,0xc51e155c1544153015,0xb0ae60ae4238ac20ab,0xaf60af40a840a624b,0x532051b398a3430af8,0x80552053f053705330,0x5ec515f4655dee5c55,0xbb9d6455315c55f059,0xf057e1cf0a740a540a,0xa45820dc5810580057,0x302c286b9e1610160c,0xdf934f4081d1fbee2c,0x88588118b0e1b3fe3e,0xb180b160b140b1263,0x200b1e0b1c00b20b1a,0xd15f81648e510b220b,0xca82bf92f859405931,0xb280b2c0b2a3a2c002,0x8b32078b300ae8b2e0,0x59b2570b0e0a2cd14,0xee916207459d1ec59c,0x1670167c16247459e2,0x52a29e2c502b31680,0x7459405930599058b,0xe16846fdca21644163,0xc702c68e8b2e0b0637,0x782c2168b420b285a2,0x459a11f0ba9e3ebe2c,0x2d114c59e059d29ed2,0x8554590053a11e2d08,0x5a5198b480b4678e]) (by decide+kernel)
def stopd8_21:=stops 40 [0x3d820c4c7b044c70fa,0xcb0f6341131ec11358,0xf9d044c7f26445f044,0xd12f4208997c1130a3,0xfcb342bcb04107e961,0x7cb222fcb1027cb102,0x2ed66c7f1a11fcb222,0x8744b71d1385d821d1,0x5fba1d12fc745616e6,0xf097e10824bf1d114,0x13e43317e682663dc2,0xe099851df99113e433,0x4107e84ac5f2e0958f,0x5c10e1f6b82023ed70,0x3dd704b07bae0830f7,0x5c1161ee69704]
set_option maxHeartbeats 0 in
theorem stopl8_21:stopL8 stopd8_21:=stopg8 (stoph 156 1443 [0xde7851698626eb3755,0xd8ee833640e169c671,0x41e9a8ffac2bdeae5d,0x93193e8b818c4b922d,0x482d584e2d51ad9c5a,0x45ac11fd45aa3dd62d,0xf3f45ad3370b5666ef,0x6bc00940716b834977,0xc016b804e0d5d5b8f1,0x1ac5b02d16bc16c416,0x3e6fb6fed9ebada2d9,0x60b640b626b6f3cf5a,0x2da82da16b380aa0b6,0xcb7d62db16db8b6c52,0xa05b93516e0b75f16d,0xcc5b7005535c5bb05b,0xde82de00469483201b,0x82e002df82df004782,0xd249a2e182e108e2e0,0xe30f62e282e202de16,0xb920b900b7a522e382,0xf948b943d8b8a0b7c0,0xd1de2e602e002e582d,0x5cf05ce05c1019205c,0]) (by decide+kernel)
def stopd8_22:=stops 40 [0x5c409f5c40bf5cd0af,0xfd8feb87ecbf5c889f,0x5b84d420f71cd085f8,0xb105f8416b107b84d4,0x17e13a083fc8ac7f22,0x41070fb080841f613a,0xee104583dc20c107b8,0x105f8410b0f7341041,0x445f90104fb41057b4,0x3fdd04107f88444f88,0xa13cc21819761040a,0xa13cc2050d83cc20c,0xa12ac2050ac3ccd04,0xc805097614229655b4,0x889b0a1445d900a126,0x8451f6e820509f6142,0x102]
set_option maxHeartbeats 0 in
theorem stopl8_22:stopL8 stopd8_22:=stopg8 (stoph 260 1474 [0x900b8c6b68b9c3bed6,0x23c62e704e2e81af8b,0xa05c905c7296c08ba2,0x528c5cf05cc05cb05c,0x2e99ecb8ba47a68ba2,0x4b79eef175020d5b0e,0x82ea4be3f4d1758175,0xbaa175c2097bce6dbe,0xec069be241cdfef99b,0xd1748e7c62ec801282,0x16cd47b7ebfb6fecdf,0xa2ee0ce2ed802a82ed,0x2945db05d80af0ba81,0xbbe0bbc0bba5ffafba,0x5c5e205e1198bc03b8,0x73528bb214e17c5e30,0x522f30cc5e505e435f,0xe905de09cb8bd00bce,0xfdc3a3bbb4d959f5c5,0xb21c5ea2d0094dc94b,0xb49ee2a5eda417505e,0x6f1790177c7feff27d,0xe05ed05ec0d7120ff7,0xdc01c9775f0094b45e,0x945e505e01df1e6785,0xc77df317bc205102bd,0xebe7b45d505e605e10,0x46e2eb12dbc7f68f4,0x80402a7f9b62f11cf7,0xc13ffc2f908e2f882f,0x9f7bf753f4f8be6019,0xf521fe7d21e2fa007a,0x17dc17d827f3818405,0x1e2fc02f81af936f9b,0xae2fb82fb02fa02fb0,0xbf60be26be2fd02fc8,0x5fe398bfa0bf80bee0,0x80258a45ff3df7bea4,0x41800a45f915e917c,0x17e857030418]) (by decide+kernel)
def stopd8_23:=stops 40 [0xe6102fec1e61050cbb,0xb2ada05f95668205f9,0x5f936402fcbb0bf14,0xfb0bf444d85fa22ec8,0xbb0817e28fb74102fc,0x11c6c07b08c0bb0848,0x3404759a0808f30830,0x1b6108023eda022ac2,0xb20089b2008bb08401,0x88db080911f64d608b,0x5d82444d82445d8404,0x4f45d840428eb0430a,0x1c3cc7647b083b25d8,0xb6870ab08d0e1d6682,0xc2ec210386d842070f,0x1359c2ec81c26c81]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_23:stopL8 stopd8_23:=stopg8 (stoph 386 1353 [0x62b468fb3f5f18086,0x830308e30283021c8c,0xafc60818603199e303,0xe821812cfe61f0248,0x28478c1057e3048302,0xd060c06051d182c18,0x84000b0c1e0c1c23c6,0x50cf1844a460619f1,0xe303802a8309830903,0x5404881850d7c60b19,0xc030b953861617f18,0x1c061b061a19e30c83,0x80d7c61f061e061d06,0x406230622186210d18,0xc4e0c4c0c4a33c62,0x2b062a35f678c520c5,0x62e062d062c010c06,0x2ee82e202cd953862f,0x2a30b8067031883180,0xde05c505a3059c1a9f,0x63306320630062205,0xf50637063606350634,0x831c02d20d4f861800,0x8b60582863a083431c,0xa8c7623e311807a86,0x20031f831f031e831e,0x320041a0f1904cdc3,0x200718c32203218321,0x8e0c8c0c8a0c762a31,0x177ca9c30c9c8c900c,0x864a062535f1464915,0x325831e831e031a19f,0x783270326832303260,0x31a832803131af8a32,0x8d7c647065129e3268,0x16b81948d459d05186,0x80f194c15d17801718,0xcac0caa23f9195018f,0xcae0b3a0a30d9af8,0xaa32d9c8cb40cb20cb,0x4e30c8a108865c05a7,0xba0c9a3d8c7e0c6c0c,0x51934197c1978008c,0x480637062800960660,0x75c662066105a7d3c6,0x98ca78bc2354e1870e,0x303328332001abd4f1,0x3e6430e804b0333833,0x4832008d1f17954668,0x336833603358335033,0xdc23f91914e7aa0608,0x8ce40ce20ce00cde0c,0x38814add8c3c018203,0xd8960ad7c62d28f6d5,0x188314806082f10f62,0x5064f064e064208243,0x6690663065d0656065,0x75067429f19cca9cac,0xc14f8cee72c33b1cc6,0xcea72b19e8e633c833,0x5296e33d8cadbe2f19,0x238cfa0cf82ac33b80,0x1d1790abc3399c8cfc,0x6791d19fc1467c0678,0x19d074519f467c67f0,0xd796c6810680059e05,0x3d96e34102f282e402,0xc1678146751d478a3,0x19fb7f91a141a101a]) (by decide+kernel)
def stopd8_24:=stops 40 [0x2ec21c446d843888fb,0xb9c1852ece2226ce22,0x216e10a64b70825a5,0xb842030f708d061cf0,0x11ae106223dc210186,0x8d2c1ce10aacb70831,0xdc210b06b842160f70,0x1cbe096111ae12c223,0x13e68817e69a15e102,0x872dc30fe69113e688,0x826e7b1a0810e7b040,0x6823439cd04687b9a0,0x7341081ee6820a59ce,0x4447b9a205b9a0840d,0xcd0c296e6822235cd0,0xd3a087b861dcd062d]
set_option maxHeartbeats 0 in
theorem stopl8_24:stopL8 stopd8_24:=stopg8 (stoph 223 1670 [0x80b25e9c37697aa59d,0xd78bacfd3e43a167dd,0x4c3a67ca3498a61d73,0xd1eef36fd3cb734531,0x89a669b1d88476a56e,0x6252adba577e226d6f,0x7423b913a649334c42,0x1c1c50262a531e49a2,0x43610338269e2c0c63,0x758540a8442d979d55,0x7e4fd10e674510b66e,0x4763a0629fa20b360e,0x2a7e9550163e7dbd3f,0x210a80a9d3d85008ac,0xa0115d6662d3c82ca0,0xbe441396a3d5cf7890,0x36ae5e93adab9794ce,0xb2809bb4af3f5701ea,0xa5edd9414ab789b9ea,0xc43b38a045a25052fc,0x877f28aa376d6b005e,0xb6b45c90b1c4ce1289,0xc4275ee2d7b973beb7,0xb0b2969c654152d5ac,0xade9dd783ed671975e,0x94ad77a44adebf0f15,0x15b5c7581d6cd2eb]) (by decide+kernel)
def stopd8_25:=stops 40 [0x2dcd78087b9a0828f7,0x2dc2522d82522dfc04,0x23458739a085b8429b,0xb7084161ae1082c3dc,0x8444b0f720b09720b0,0x25f0c2ac2dc222586b,0x27da4e2bc29c7f082e,0xf841292fe72227c84e,0x20d09f20d0bf082425,0x1477ba08d0ef68889f,0x2293ac23415f3ac234,0x1293bc23420539c234,0x8342bc2341213bc234,0xa2223da222bc83423c,0xf59d1fcdac7f3f51fd,0x7ead0a]
set_option maxHeartbeats 0 in
theorem stopl8_25:stopL8 stopd8_25:=stopg8 (stoph 224 1719 [0x1f1c8420a5866989b1,0x1efc578b773eddca5e,0x4d524caac8c09239e8,0xe024834573c0251145,0x274adc2f7a121cab77,0xc533e095b134ad3deb,0x6aba55a3154c9469a3,0x103403043ed559b515,0x214668a741611c3156,0x21009a29d058470b0a,0x4fb4c93acc907dae8a,0x22dac942cc93ba9d1,0xc809855d4ceb0417b2,0x9d35cea0595d4c105e,0x2552c28af602a82805,0xdaf326a7c44a775f62,0x1691e0740aeeebf110,0x67c096228115aeeaf1,0x48a85950154afc46a,0x2038c5a53055015403,0xf323b46df65c06705a,0x1545b92ad167ad8b2,0x80aa38602d01b08b21,0x9f74c0740ae8170b3d,0x7828f37c739df43e73,0x83e139cc817081d008,0xc9bf5832165c92e498,0xd9f28df3c9b27123db,0x6e4]) (by decide+kernel)
def stopd8_26:=stops 40 [0x42bda114956d057cab,0xd1674af36b68578c7b,0x296479014b2bda0de,0x1fc52d111e29688af2,0x1c5f4071fd67c5f59f,0xfe41117e103103dd0,0x1008b3fc2101293fd1,0x7f90444f8408b2fc2,0x4051fee821037dd042,0xc206206b842028df08,0x1166f84202526fa217,0xfc55c7f157205f8420,0x9008b2fc3102dc3102,0x90144f90145fba204f,0x813e406849f157204f,24]
set_option maxHeartbeats 0 in
theorem stopl8_26:stopL8 stopd8_26:=stopg8 (stoph 344 1561 [0x3391b9cb7d672249b9,0x373805286d5f222867,0x3005248bc9be7936,0x80c0048a35402db8dd,0xca6548dd412ce9e374,0xa97e79a46eb0a644d3,0xbb0192821c878f0498,0x803778377037689621,0xc01bb01ba0b6371036,0x4aad1bcc1bc81bc41b,0x5a1b201aa44b10dd81,0xa0dda43f4dde5cdf5e,0x2357146f42dbddd8d5,0x828dea0d5c0ddc0c96,0x6f706f60a54326002a,0xb3c1be0746c811fd7c,0xcd06fa2951237c88f1,0x686f0298cfe0c9a520,0x3bcb8d400d360d9025,0x7d0f77635510fd34a9,0xf111f37c2839dc58a3,0x41bf0146f51ec6fb06,0x894a1938a651be81b4,0xe01cc23e68a37d0355,0x190704ff5237d028d9,0x28da40de80de40c9e0,0x686f006503427b8f04,0xda60dfe0dfc0dfa25,0x3c7000df4374828dc6,0x770ef23ddd1f345cbd,0x206fd298e025de040,0x6a038188c70306fc07,0xa367807308f9a28a3,0xca20188584e72b8e06,0x1ada28daa0e060dfc0,0x65036490e3821f6340,0xcdf4706094638280e3,0x38d02004a038ca473c,0xe5a483f3e8d920d604,0x155aeed8aa053b28e0,0xaa49ed76c7043bf0b2,0x28e100ae8d040ca601,0xb63828afac51c24a7,0xd6c15009ded1c20195,0x4db175f47c70b070a2,0x1545568b6e32a83839,0xa6d47c0c831f0e185b,0x68e0c522a809af53fa,0x56050320a40233170b,0x94d7f536db470906,0x1b28871c341a0c195c,0x6e1e1c401c3c1c3807,0x38900ee8e226be0129,0x28d080cb03be3f6f12,11]) (by decide+kernel)
def stopd8_27:=stops 40 [0x9493e402349f0c4097,0x8de2e63f9008b27c80,0xdc2462f4246447ead0,0x974842fc80fe1116e3,0x1ba1052237dd04446f,0xf202f8445b8d709191,0xe2e90888df0888484d,0x19117b19117e27a88b,0x9f297445ec61f630ff,0xe27a889e14889f7488,0x12cd93f19113b19113,0x89f0a7444f94ba2275,0xcba5113e884849f45b,0x8c28a2fca8c6f0e11f,0x2de10bf081ea5f]
set_option maxHeartbeats 0 in
theorem stopl8_27:stopL8 stopd8_27:=stopg8 (stoph 239 923 [0x34144da05a22d11ac6,0x8342832c963216e41c,0xb8a2760366838a0389,0x38a9a8e145a288d833,0x8a26a038b02ebe8fda,0xbda8fdb085b807172d,0xa3870ae289b608da32,0xcb40b6ca57462dd02d,0x300d960aee7368e260,0x341b8e320af00de60e,0xbb837b0366035a148e,0xfe8bae0e380e361a2,0x65c060f05fe2993112,0x306a1069d04c406860,0x6f306ea06e406cb06b,0x804cb04ed070006f70,0xfb5dd7c6f80579071,0x38e82d3a451be4a45,0xe0d980af00cba5238f,0x8390068dee0dec0e3,0xf09a64c43918391039,0x4c50687065e061005f,0x6eb06e511c6a2069e0,0x8071f0579072404ee0,0x74144ec1dd7c65f06f,0x60291b3c1c781c941c,0x5e814e81c98a46f906,0xc9c3714241c9817bc1,0xfb48bde0af60a14731,0x9fa3940344033084fd,0x8729050904c4046e1b,0x15f05410d120cc4206,0x63398e580e560e5473,0x948af453c72d053a06,0x396834503321f62d6,0x6e6397839702bd8285,0x941cc41cc0131411bc,0x15f01c00170c1a2c19,0xc81a8c1a3019981c00,0x1cd01ccc1cac1ca81c,0x6919a4a45e798cce73,0x1cd8e691cd47b1c28e,0x1c2c]) (by decide+kernel)
def stopd8_28:=stops 40 [0x7e2a210b71517410f7,0xa0828ef1db1fc20ed9,0x8242147f84187147f3,0x2117c12117e1210a3f,0x8bf09d8bf09d851fe1,0x4517e1024451fea6e2,0x1fc1223f840912fc24,0x17e1ce2121fa1ce012,0xc1ce5e8738e2fc39c0,0x523fa9d8fe1ce20bd2,0x7397715a3fc558ff1,0xbf741ce5f8739c2ec1,0x16d3f844d217c1ce28,0x4840a7f0c7a42dc024,0x1663fc588ff15e3f80,0x82052fc010297f]
set_option maxHeartbeats 0 in
theorem stopl8_28:stopL8 stopd8_28:=stopg8 (stoph 222 1787 [0x4a9b79557e4adadae9,0x103d3e9f59d3d92f1d,0xcebd76691ce01cdca3,0x4ca3e78ac92485b482,0xa47390d64905cf9491,0xb9361b22c54a8b5ae2,0xb299473a072a198b17,0x1244b8e9008c071473,0x52f44e8a90a7523f10,0x14e1cf9651cac1c74e,0x95991eb9b66e39e1ae,0x7e4dfa39e94cda75fd,0x1ca91472c198e186b6,0x7073ed91a873739f29,0x4d02481452310e7c0e,0xe7e11680b30e947daa,0x1e09c549c3a010fa98,0x102168a5adaa473707,0x94ca4ea0a16dfa3a09,0xb71d082290a0598011,0x2e9c31ce0478e8642e,0xd10d604798cefefdd6,0x85420e8a7b4facefd1,0xacfd4fe9f1d12b5a44,0x23bc748358e8e0e8c1,0x24e130a84e4dab68e9,0xa8e8e0e940e920e8c0,0xa41ad1f37eedfa3a59,0x4c074c074a35b79e63,0x13ec6cb937ec6c87]) (by decide+kernel)
def stopd8_29:=stops 40 [0xc49c0243f849c234bf,0x5f8cda42fc49c1243a,0xc5a8fe24e00bf5a348,0xd8fe24e08ab127105f,0x42dc5c5217cb463f8c,0x16a11a5f8fea42fc32,0xc1d611a4f85a84693e,0xc0920469f60120469f,0x4696e55e3f8b884697,0x10234bf1fd08d2fc30,0xa5fe608d2fc234717f,0xe04697608234bb5c11,0xfe0b5dc4f8468a2fc,0xcb70b50090de0b5009,0x5004f85a802fc2d442,0xf82d4713e16a00be0b,0xb5a45f05aa62]
set_option maxHeartbeats 0 in
theorem stopl8_29:stopL8 stopd8_29:=stopg8 (stoph 134 1869 [0x10813e058b343a67b6,0x5008a21a21308482ad,0xfef31a29438af68164,0xd84281568e4dcb7ac6,0xdda2a300faea068e5c,0xd630b32d4dab634114,0x984d95da7d31840f81,0x2d6b0ad6b7acf84520,0x177dbb9e980f82dd84,0x221143c8207c018a8a,0x16dd8547e9d80f831f,0x182e9b401d6dd83ad9,0x8ce7c116ad89ba04,0x568cbb7058987bb4e2,0xac0b11]) (by decide+kernel)
def stopd8_30:=stops 40 [0x5045dc5b8fe16a20bf,0x85ac5c97616a70bb0b,0x27cd05a93e16b1765d,0xa290bd087485f05ace,0x5f94ea42fc29d216e1,0x9371fc1d7b89f0ebdc,0xd087dc5f0249b8fb00,0xa1a23e8688fe1a3b8b,0xdc5b853ee2dcf4f717,0x8be01b8be01b8bf10b,0x8bb05b8bb11b8bf4db,0x90de0eb0090fe39b,0xc3ac717e1d6009f0eb,0x7597f17a3f8758e27,0xbf0eb385d875822ed7,0xd07593e683ac]
set_option maxHeartbeats 0 in
theorem stopl8_30:stopL8 stopd8_30:=stopg8 (stoph 92 1900 [0x8adbfcb72afa4eff17,0x8bd8aeb3eacdb72058,0xf1425f98bf285b9ed1,0x4241408a01aa518408,0xcf015e926f59bdd508,0xad5cc835ba0a848fac,0xa04527de0ca683676,0x72ec1d720d5c9b9d72,0x3f5adb589b5d626c12,0xebb8ec2f2a82861]) (by decide+kernel)
def stopd8_31:=stops 40 [0x42dc3ac517e1d7389f,0x9043cbf107485facba,0x5fc44828ef011121fc,0xd217e13a909f09d48,0x800af487f061a427c3,0x243fc0241c7f52005f,0x70c0121eea1217ea00,0x487f50485f806490f,0x9921bc013243fa50,0x3ec100487dae0090ff,0x400bea40121fc00e24,0xf8036487f280090fea,0x90f60c0121ec180243,0x487f00107487f0064,0x19921fc580243f805,0x3e8008487f2e0090fe,0x7121f408024]
set_option maxHeartbeats 0 in
theorem stopl8_31:stopL8 stopd8_31:=stopg8 (stoph 205 1918 [0xe01b3e740830561585,0x3020c759145008ac06,0x68bdd4e87b064c500a,0x1da2f5924b808f22ed,0x20874e04784e1cbde4,0xd5eea661fb4e70b65d,0x30b615df711325d270,0x2bac2dd81063ae8106,0x83082b39a7062864d2,0xd769dae133acd70980,0x34f038c3e2920418c1,0xaf185022e3ec14d174,0x9e3d3c43023c2bc9b8,0xa78ce878e20479768e,0x3a4caeb63c08f05921,0x5d9b938603610e5ab1,0xe4af9770b666e55622,0x436da75a31154267a6,0x959c62c437b145a70e,0x22f416172ee1665d85,0xdd6720c5023c971f49,0x2bb2bd8106085c3819,0x95edc2ce045b393ac]) (by decide+kernel)
def stopd8_32:=stops 40 [0x3f804e487f1a0090fe,0xe38bf009051fce8024,0x984838fd309071fe35,0xa41c7e98485e98485f,0xa41c7b853a41c7b88d,0xa64838fe0e5485f8d4,0x15e7120e3ec1241c7d,0x214a62f90a5217dc12,0xf4a6487d103a6487d,0xfb826487713aa64877,0x90fa4c2121fcb93243,0x93243f931c487d024c,0xfa14690be4c9051fce,0xf097e41290bf2c2121,0xd713297f9920a3bd20,0x9fc8feb8fe4bf2651f,0x2b242fd756487f]
set_option maxHeartbeats 0 in
theorem stopl8_32:stopL8 stopd8_32:=stopg8 (stoph 86 1322 [0x79f2d1e7866515ed96,0x1d8c1e7c0c74407820,0xc7a207a107a0078303,0x7a30d1e08fbf477d0d,0xec62324023291e90f4,0x184966982418ef8438,0xd383d304bd9a3d283c,0x107a00771330404783,0x98147a50785059207a,0x478607a71d7b1dc81e,0x59408f078605020c7,0x7aa07a907a805747a8,0x41eb01eac971ea84fc,0x92c93028dc71eb41eb,1]) (by decide+kernel)
def stopd8_33:=stops 40 [0x487f56485f2eac90fe,0x1090fd0d5485f2e0d5,0xeb8e243ed702487dae,0xee3f9fb882fc735217,0x90bf22d1fc411697e7,0x7df4485ff41090ff54,0x51fe20e243ec10848,0xd824828eb2490bb109,0xce90be137485f7a485,0x7a97eab63fc5f8fe3,0xfdd2414778b7a42fd2,0xdc4517e6de3f9b78a2,0xbe1874828fe3711fc,0x8490bf849051fc30e9,0x485ff64828ff8490be,0x5c2aa5ef6]
set_option maxHeartbeats 0 in
theorem stopl8_33:stopL8 stopd8_33:=stopg8 (stoph 158 1966 [0x11e43a3269023c558d,0x23c471023c663f618,0x24170b300b045805d6,0x764f26c9bff7f922c4,0x73b20e0a84e727d2dc,0x6d9bfa1d500fd02f7f,0x383b5f7f0843150d63,0xf6f1bcb2ebeeea7940,0x3bea3d7f99e04c14e2,0x503708c59e5a2bfa5b,0x56ec406e018b1cfb5d,0x5bb13040dc1ff3dd8e,0xeb5ea77b03702bc7f9,0xcbdb1b4e9a7b3e4dd2,0x9ec6b2a126c17bd7d6,0x86565d408a2dba85ef,0xc5bb568c83ab298629,0xd409bf6e94596376a0,0x12d3375f]) (by decide+kernel)
def stopd8_34:=stops 40 [0x7fe3fad28fe2aa20bd,0xc5e8aa802f4d0aa96e,0x3ff2f5694554bd1551,0xcac4017e68554b5155,0x8fe562b4e5f958882f,0x2fcd21196f1823fad3,0x165b86002167b8dd80,0x42cbd340042cf70c2,0xa47f5a9105fc618fe6,0xea10b2df5085883dd6,0xb73518a5b9a10b107b,0xcbb0df1cf2ec21c42c,0x42fc37e2083f437c78,0x1be38bf0df005f901c,0xbb0df3d12ec37c417a,0xd5147f8c71fc37d51c,0xdf2032f]
set_option maxHeartbeats 0 in
theorem stopl8_34:stopL8 stopd8_34:=stopg8 (stoph 153 1986 [0x55b496717f599dbd17,0x45fda7da29858bb680,0x8855561d68c4b3a0,0x58f576d24b38bfad8f,0x81b81460a5ed271630,0xfdde61149e50fafdde,0x3ca2f52e4f680450fa,0xf4b37f3ffbda6bd20d,0xdae1f65f65d9c5f9f1,0xffc8a1ec147f76cbb3,0x804822130c4135398b,0x9cb5dea03816fbad85,0x96f6de0319eba1e095,0x37b4fab2470eb8375f,0x96f4ddbdb9f4db014e,0xaef5f759851dbc9bf7,0x4241e5]) (by decide+kernel)
def stopd8_35:=stops 40 [0x7d6acbf8c91fc80c7f,0xdf2fe32c7f5ab1fc3,0x761be28af0df9c5f9a,0x9762fa39e5d8c78e79,0x7d808839e7d8e78e2,0x197631e3c65dc41cf1,0xf19f638a3c65d8be8f,0xc017f1040f19f60220,0x97631e20bf8cd1fc63,0x796e31f1a25d8c7c67,0x11fe3547f8d31fcd0c,0x84784ec42be35c7f40,0xc771a71fc9a47f09d8,0xf17d005f961072fc69,0x882fc5f4713e2fa009,0xbec6d9771b23f8be]
set_option maxHeartbeats 0 in
theorem stopl8_35:stopL8 stopd8_35:=stopg8 (stoph 156 943 [0xaec47b11d9dd9dba5a,0xba2a547d629aba3e98,0xbe7de7c8b6fb7de4da,0x2e55f91f5c3bb7fb69,0x9146247d66f5c98546,0xc14ff2ad1dbaf9363e,0x113bcdbe3ec96ff23e,0x35ec853fe3ed01b6ed,0x2085e614a9f9e90f94,0xc43032641fc8fb00fb,0xf9808625e6aff1f6c0,0xb80a4ddba1e3a60ff8,0xc8fba5a4bff7f93e8f,0x8af7ad2e70a46e9f37,0x247de3d17937cda0fe,0x4f34f37c8fba0fb873,0x9e3e7d47c7c9bf74c4,0x5da8f6fc9bcfd1e98a,0x7e103743c7e007df0,0x1cfa2f7fe7e8dc7e2]) (by decide+kernel)
def stopd8_36:=stops 40 [0x8c7f8df1fc5f6374bb,0x10f2fe3847f1631f45,0x7e5843cbf4c21e5f80,0x94714bb8e31fc40879,0x2be3a47f8e71c52ee3,0x3e007149fe037f01c5,0x887f8e28a2bc71471,0xee180443fd4442fd40,0xd10b70d10bf0c0221,0x3bc044a0778088c8f7,0x110bf011051de30044,0xa3fc44c28ef3110bd3,0x9a2d10f72d1041fa69,0x63f968828ef8812a5f,0xa97d5a217d5a217f1d,0x2206]
set_option maxHeartbeats 0 in
theorem stopl8_36:stopL8 stopd8_36:=stopg8 (stoph 196 2019 [0x33d78f937e80e01b6,0x703d67b01c0a7e80e,0x701bd8e5ec4513f26c,0x84dd8362483ac06500,0xc9b460381e8bf6930c,0xed57da4f26f9376ff3,0x1910c07c3510e7e0e6,0x2b0c3680f801527a03,0xc5d23bb15d0f6e69c1,0x3fef59843b7bbb7643,0xdd1fd906db08b97afc,0xbb0a1f76ce30816e1a,0xfc9f0794e0c603fc2d,0xc005b8b58243adc56a,0xd778b26474f6fb9a0e,0xed03b4d62ba04996e,0x99240ea01cc1020ec1,0x59b40e735b36c71205,0x9fdbf27d07182083b8,0x9abede4873fb7edeb3,0x1a369b0100e40be15d,0x4207a041f45c0c6,0x78154011a1be40c901,0x368023404ac022cb]) (by decide+kernel)
def stopd8_37:=stops 40 [0xf105fad68feb5a20bf,0x5fea8820ff88a8bf37,0x22083bfa441077ea88,0x47f8110af882051de3,0xf881a65f843c42fe3b,0xf1e23f965af2f63bc7,0xe195d9768063fad88f,0x84e95d93613a5765d8,0xd95d8619365761865d,0x4d84e95e97638657a5,0xa4d86195e97613a57a,0x864f84e8e193e18657,0x61c32dc70c017e3861,0xf51fc70c417f1e63f9,0xd6d47f8f71fd6cc7f8,0x27430c9f8f91f]
set_option maxHeartbeats 0 in
theorem stopl8_37:stopL8 stopd8_37:=stopg8 (stoph 78 2000 [0xd164f26dff177f936f,0x5904b0603788c0703,0xfee4b9beb20fd80518,0xf63d178d9c0ec01d18,0x68b240fc07f907f800,0x364668ed03841f48d7,0xa07986f91fccbe51b0,0xef26d1c1203dbe15b8,0x3386920339f6afe83f,0xfe81fe8bb17fff9460,0x1be551]) (by decide+kernel)
def stopd8_38:=stops 40 [0x62fc274013e13a00bf,0x13a20bf5c13a4f84e9,0x7f09d3732fc274413e,0x9d9c4f9a09d27cdcc,0x13a4f84e9627d6dc7f,0x613a4f84e9b993eb62,0x3f1f63f84eadb93eb6,0xfd6ec7f5b91fc30c71,0x6209f5c1864f960c32,0xf861ce27cd06193e18,0x4f861a0193eb721864,0x64f861ada93eb76186,0x579eea9a00bf2c18,0x57b23dc305796e18,0xc41fb1fa3f980af2f4,0xfac15e5f47f8fe582b,0x6ea20b]
set_option maxHeartbeats 0 in
theorem stopl8_38:stopL8 stopd8_38:=stopg8 (stoph 95 2043 [0xc0653ff134f68d3e71,0x9f40d6043f7cdbd687,0x801fbe6216016427ee,0x490308fbb7b7ac02c,0x6a6c805890268fbb78,0xdb21b087d7e016497b,0x4c75ee0341b70fafd1,0x1bf9ffdfd26cdae102,0xc1031817f624984059,0x70811a12cd028e024f,0x849e727279fec9f]) (by decide+kernel)
def stopd8_39:=stops 40 [0xfe40c7f9011fcdd47f,0xbf300071fa6000e3,0xf11b0038fd3000bd30,0xe3fc394017e14e00b,0x70c0071fea0717ea00,0x61c5b861c5f860038f,0xe37990e2dc0321c7b8,0x38ff009871bd2800,0xe00e0e3ec1001c7d96,0xbf00b071be10a0071b,0x1c7e180038fe0038,0x53802f846c00e3f0c,0xe3f94001c7f4a005f,0x6438f60c0071ec180,0xe3e8b001c7f261c5f0,0x38de007071f40800,0x85]
set_option maxHeartbeats 0 in
theorem stopl8_39:stopL8 stopd8_39:=stopg8 (stoph 299 2056 [0xcbfad838920379f76f,0x5b23e66fad8dc3c7f9,0xf52314be483c7ef5f7,0x38ff3f7d7e878d91f4,0x892fb064a3c4b0518d,0xc4fab324d672b9941d,0x9b0610000c4118b346,0x380ca332c4b3a55aa7,0xd2ff44b50e3693ad9f,0xc93083b9e873b37d31,0x7d8e24a3d1d3c7a797,0xe4fb586d6e8aa97432,0x76602ac6b4681665dd,0x749f086d647a32e910,0xa98538d71ce3bd6931,0xf751ea914e87bbec21,0xb596ea507644040d21,0x581a4186884f71a727,0xf4d61c869656abe5bb,0xd2af95e39d6da8e905,0x535c6d01943fc01650,0xed61c90c0233597c34,0x23f3eaf6810ec3df95,0x98fe578ff00ca1051b,0x4a70879c1fe102cd87,0xe6e1a091e27c4d301b,0x6b2ff3a69061001a7a,0xf197d1f36b2ffb8400,0xd220cbfadadbe112d2,0x12041aa22cd1b13ea5,0xfa8d5ad682ac6b97c4,0x69eb594e1055880eb0,0x41b658eb692e97c45,0xa80ca5adad836ba069,0xb74221e750b2ef0483]) (by decide+kernel)
def stopd8_40:=stops 40 [0x1c5e801c5f005838de,0xb865000ff505f65f98,0x3282dc3282fc328007,0x3dd400647fa808d2fc,0xea1916ea1917ea0032,0x817ea00503fd408397,0xb7a00ff94a001fca2,0xea0009c9fe29a00bf5,0x2fd40de803fc009c97,0x5000fb00a9e5f8de80,0xe314003fd400387d82,0xff0855000df5002c1f,0x2c37d400587f9a5000,0xf5020bd500051fea00,0x2725f8a68fea16f4b,0x505da81bd2fc4e47f5,2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_40:stopL8 stopd8_40:=stopg8 (stoph 421 1338 [0x83a08372d20d820ec6,0xeaaf9327987ef9d2b4,0xc779091e3c5fc41e16,0xd48202d8720f4d74e5,0x530c83e00d715f20f0,0xb6ccbfd907e2fe2e5,0xbbebbcd035c20f4210,0x8b40d708410eeed1fd,0x13be1c92110210c210,0x7ea0b84c3279d6b77,0xec3cd2114b482000d7,0x4006b842384230ebbc,0x5a4258425042487642,0x77909a108610841098,0xa80f86b1e286752138,0x84f079017710785b0f,0x2bfac8501773bc83c0,0x85231da41090fa90a2,0x6affa3c584298c96e8,0x9dab789fb02a401f02,0x42b842b042a842a1ac,0x2a1ad5f216421605bc,0xeda215c216c2168264,0xda41098cb64c2a264e,0x85d15fc68c85c09d3a,0x7590c05a42f842f04c,0x5aa0f3f21882184fbd,0xb4852083e33fb64318,0xa0481edbcfc7e83547,0xfd61689844ce7f69d9,0x1942190a79e7681200,0x339aa3c09033f21982,0x6a4a3e9d390d06bc64,0x990d6126cb90d410d2,0xa43218e1c8543dd7ae,0x90aa7b8c947a390d86,0xc109e428a5c83435cb,0xda106810ca10c610a,0x490cc10b8108c67ec9,0x9f83939f908e320318,0xd77e4111a909013ab3,0xce67e42e98c8490d84,0x21b41e4457c4370190,0x8353521c001f021bc,0xec84031c24991fc823,0xb99cfc85e0853084a0,0x60fca41a843483c90a,0x8872092104b487119c,0x9921d021bc21ccd6a7,0x9094fc42b9693adaa3,0xf6ea03e1ac78a25c77,0xed20d820d84dc42110,0xa5b21b0d6421841e84,0x77261d5eeb690be109,0x10ea7a2cb3403b8c1a,0x9a493f65c790ee10ec,0xf46b2487908783dc7e,0xd43487c2145e90f610,0x631921fc21f821f421,0xb341fd2c9304888000,0x1f0f405539364eb873,0xaefc88133f018c072,0x6882231910401521b1,0x7f9f90fa10f010ec42,0x1108110601527]) (by decide+kernel)
def stopd8_41:=stops 40 [0x5160bf18a0bf5070bb,0x1617e69417e10aa0bf,0x517ee9417ea2717ea,0x8017e01517c01517ea,0x2fc5a4016f88016f8,0x5f866c5b866c5f8dc8,0x7ed06c5fb26c5bb26c,0x8e1f6080363ecb006c,0x35e5f806cb0df00d,0x22dd54c017e006bcbe,0xc300647b862fb2dc03,0x6a05f861072fc3322d,0xef283003f8300dc7f0,0xca5f860190f72c1801,0x706007f860198ff003,1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_41:stopL8 stopd8_41:=stopg8 (stoph 411 2181 [0xccff0c681ffbf601f0,0x397673fe0865062ec6,0x926fd93acb6b2063e9,0x7e9fcb1b5b0e4b347e,0x621daedfb02a401f02,0xf2702ab848935651f5,0xb6f3f28967f8e1fef3,0x4501dc8cda76681047,0xd4f3ced0208cfc9e42,0xea8f0208cfe436121,0x84b28e98400072fe36,0x744be0ff8d0edf618e,0x3f1443efd2fb091607,0xd9621e3da5fb49e797,0xa00b7d54e56b417a1a,0x7dde19a96e36b50144,0x761db02ca2a21040c0,0x51032c596dfd091807,0x3bc21c50f76d57c16,0xa58776d60268664090,0xc1e76ef25d6dadebbd,0xe81bbc2023ed022abe,0x5036caccb1ac24681d,0x5418f57fd0d3cd093b,0xf3bdad57db88405c00,0x8e3d5f8f14a1e957cb,0x99612380ef80c20325,0xc77b5b5a293e973f65,0x2b7b01e0e3c3451d35,0x14a74ba9be0d89c7eb,0x9703df864e1a18391e,0xf4a3f9ae648204d081,0xd8651fc3280ff07749,0xd2601f097e2667a530,0xd6d49b45b5d743bf1a,0x886d155f024c57c3d,0x4883f213a1e002c5d0,0xaf13cb8a1f5fbbdb5a,0xd17593ba1e092e3e1f,0x4c50fafddf14912609,0x6bfc4c546e87841ddb,0x92b8b4ed35eed15d97,0x95e99a28a0b89ac3f4,0x2275a5a3c08b0ccfa2,0x5ad41dae3c626b5a24,0xc5dc6d6db661ddfac0,0x533d12976d0fb2dada,0xeb5a96ae8]) (by decide+kernel)
def stopd8_42:=stops 40 [0x3dc300387d860400fb,0xa00d70c02c1ee18600,0x587b9a0c00f70c10,0xfc2f4017e1802c35c3,0x2fc310006f803692,0xdc300a07b861072dcd,0x19316e1802635c3502,0x60c0371ee1821c01ee,0x35e506007b8601b8f,0xc00f7941801ed2830,0x198f70c00794f714d,0x6181003cd706007b86,0xf70c17a00f70c00e1e,0x47b862000d70c00da4,0xdcb062dc3002fc3001,0xbf0d98bf1e51fc3642,0xc20bf5c18]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_42:stopL8 stopd8_42:=stopg8 (stoph 426 1889 [0xfa88c408b61a5143cd,0x314d6edec796038f54,0xe2148c605b723140f0,0x29db6eeb242083cb91,0x84629f7ae5c8c808c7,0xcf29d5104c5a2da464,0xd11964a46502916e3b,0xc8cc1d763b519a8d,0x7943ebf77919a6b1e3,0x41b84121cea8721082,0x82405b48ce1d230cd6,0xd0843083d082708370,0x118410d81170738889,0x4eb7b163a56ec9088,0x16d8e50b76ecb6e463,0x3cb637445c83cc11c2,0x2e26b0edc50f234023,0xcbd3b28e7f5692e6d0,0xf5b228b6dbe3c17135,0x44b45045820f8b797e,0x109011a45bb71fa423,0x8b01048cdb6e2820e,0xf68fda239f95a2b9a4,0xc91a85b822c11a64aa,0xae5a46b046a96e0838,0x7d7e46c16e1f68b291,0xba46d9691b411b25b8,0x781038ed4a7641401,0xe65231d9c16cbbc8dc,0x341e3023740e965682,0x27954b2237c23781e,0x8823849483f076908e,0xc80b04e422e0238c23,0x7e1f4e412967ae6111,0x11cc11ca324128cddd,0x43d91d211d05a291ce,0x8cd11da11d811d611d,0x10a8113e6b209423b8,0x24361a91a60266117a,0x1dd6ef04cc22f8b6db,0x8948b4084508ef08bf,0xe9b2424047816eb230,0x90511a85ba3b48f125,0x847901c80ace4f7ae3,0x4841c01b20b492e461,0x87914010926a062841,0x6d846c046a846896e2,0xea9f511e607818a064,0x475047394ec8a47091,0xe1e06292ea46c041c0,0x7e47b02ca47a847a16,0x415041c8c8791ee5,0x88f15bba4508425042,0x82523c820e423ac238,0xc235816dd9212c748f,0x23d0d71d29723e4231,0xd5b1cab6516ded2324,0xb235c15d035421306f,0xd4591c6470acd5cba3,0xdeb23e866523e023d4,0xa47b168222109a0b2f,0x1f811f613d46a7942d,0x3591fe11fc5a291fa1,0x2920412027aef14900,0x64b0eeda692e92063b,0x2d241097d7791f]) (by decide+kernel)
def stopd8_43:=stops 40 [0xc30b70c70bb0c08bb,0x9616e18214b70d60b7,0x5e97e1a716e19612e1,0x72dc30a2fdd062fc30,0x5b86005b86dc5b8608,0x18794b714d0c5bca0c,0x18416eb8316e1b316e,0x5e96e18e166181166,0xb70c30a5b863692dc3,0xc005c4bf0c28b77418,0x5f957802fc00b897,0xe804697ec8234b71fd,0xc01c08d3ec10008d3e,0xc8f7125005e892802f,0x80323dcd00647b9600,20]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_43:stopL8 stopd8_43:=stopg8 (stoph 412 2309 [0x31490b5684e90560f,0x83cd7b40804a11a91f,0x582b5df31b155bb348,0x765fed89c547133a1e,0x75839d0f3016d8a845,0x160d31e99d615db58e,0x270f343b16d0fafddf,0xebbc1b7c243899475a,0xe0742c2b0a1e702760,0xed0588d6c89de522db,0x8539913c0a699a28b4,0xb454950b61949a4088,0x4dfa604e477b4ac762,0xee87bbf8456b7e29be,0xb59fc909d057e1e776,0x87b5b6eedb2d7e1eef,0x3318a351e190acf75f,0xf9ad163acff20e6b41,0xc8201281e2b06304a7,0xdd912540f3c3b8dad8,0xdaf624b01e80db62d6,0xc2b5ed187c4d0d4c77,0xd5aa105a46758d4bda,0x4477841430ac1eef27,0xeb71f1348f0b125c0f,0x730786c0041a018a2a,0x20c8b75b8a5f84e90d,0x756ea620c07824faa7,0xa12adc3dabf8ddead,0x4c01e90ed5cab14a1b,0xb746dd445cf6654442,0x553d6b06dc10903e5c,0xd2f35a2dbb5bc44a5c,0xad99089d85b1b70faf,0xda277824c81e980b11,0x3ed60588d72f4fafa9,0xbb7655242db87a3f6e,0x45b5a9db141050bf35,0x12680f50044408386,0xa01194da4f6ea6213c,0x2801185fadc1110f74,0xb69163456b06c36e08,0xb2efab4f15ab63626d,0x143d508248276d15ad,0x287eadad3d6cdbda21,0xfbac566dc02f020c42,0x4722413beeb57c8f5a,0x16b6171eaf9387ae0a,0x1d629518ed3b91328,0x9a3828397a61fb4eb4,0x1ed0e812609]) (by decide+kernel)
def stopd8_44:=stops 40 [0xa89280647bd200c8f6,0x9803c1647a89280647,0xb8035564799bb80647,0x645b80a0c8f7107645,0x3dd3322dc026646bd0,0xc8f6940191af28032,0xb80323dc032cc7bca0,0x7b806470f3040191e6,0xd7322de5322dc03214,0x1ea5f000f52fd9082d,0xdc69c017e4d200bf00,0x41cdf007d25b8d3802,0x6fc017e60200bf9400,0x81be9a817e0135037d,0x50cc77960140ff9402,0xe3f9808fe080503ac0,0x5a817eb7]
set_option maxHeartbeats 0 in
theorem stopl8_44:stopL8 stopd8_44:=stopg8 (stoph 295 1932 [0xa40321602140b0145d,0x8af91646b169c94308,0xc4771ea42a0452842c,0x4a21ac94215f22cc22,0xddd49fb242bb0e4528,0xe2bf77b158e2d2ef57,0x22986485a085121c0e,0x4a30ecb93ba4a284c5,0x53842d9ac3812607ba,0x6f280aa128e3ddb8a4,0xa12920a4a40c90a40b,0x24cc75768ae929400a,0x499492980ba494b150,0x253cb494e094d09ba0,0x4042e9a878a1eaefb7,0x26129412900a049845,0xa43a4a882bba92a001,0x9192178214cc76e292,0x511ec85f2df5b36c8a,0x1185a2eafd2ac09309,0xca53ad9fb04af841e1,0xcfac5f24679690c000,0xf6032803296d3792e7,0x8e11a01bada03194da,0xcd128abc5121f39f92,0xc94163cfe9c3e8e0e3,0x6dd5c8612d16d7b1e6,0xb92a64a0af05d7a3b1,0x3317ae44311687ba2d,0xd40903dd64aa8c92a8,0x60302402524948d20d,0x16d8a0f2dde809a095,0x646452560571495719,0xdd486408b525256825,0x2deac8a46a08c1f566,0xce6a0b208eaf140ed,0x6c11a24a281da11541,0x12941290128211aa11,0x807680b20192b012ae,0x5a118f3849ea9744ad,0x3d140ed0164095709,0x240f51f5f26c070009,0x4ae1eca03394f90]) (by decide+kernel)
def stopd8_45:=stops 40 [0xc200bf0540aba020bf,0x131f603815e03817e1,0x26146f804c70fb040,0xbf0098e1b60802636c,0xfb940801f7507f0150,0x400df002e65fca0070,0x984802fe500146fca7,0xca0400dba82f80a84f,0x17d280543fa500386d,0x3faa0fd2aa17c02a,0xa0070fa940801f528b,0xa004ae7d4a225007d4,0xb32fe4147f002e65f4,0x3f4008997e5663f802,0x70fb2c0801f658008,0xd16007b960]
set_option maxHeartbeats 0 in
theorem stopl8_45:stopL8 stopd8_45:=stopg8 (stoph 279 528 [0xae96edec4afe8bf66d,0x25780d8462b12bcda4,0x4ae04ac0af1e1013dc,0x46c8cba1e776ba4ae8,0xda4b104b084b004af8,0xf1e182494b08da29ab,0x1992be0a7d2258cd61,0x650964082c095808db,0xc8b6c82d096005749,0x6020b0149660fa44b2,0xb20b415d259c255c23,0x8f25302390a64a3e98,0xe9d39056093e07c012,0x84251d3c7e76b28f87,0x6909682d1e1412800f,0x2d623c96a29e399089,0x3b512d812d01232539,0x6764b78ef325b825b4,0x13325a8b49a5d25a41,0xd0c92dc3325ac6456b,0xb19a62c82b1d0f6648,0x3982394a78e6422482,0xac88f2554253825342,0x53c732112e212e0124,0x2e81908925cc4792e4,0x804ad047381dd92ea1,0x97709760ed44ba04b,0x84bc047402c9750971,0x2f612f40bd641584bc,0x2921a0b482b1991781,0x2f813ac94f08e908ba,0x4c004bf84bf1692fa1,0x842d260c2608e64c08,0x46a4c21ac986098509,0xd90d2130a12f83d91d,0x808ec0986097d08eb2,0x97f097908ed097e097,0x924c8bb25c86a08bc0,0x2a45e84559ac9ba76a,0xf880c988098709745,0x98fa5d22402234d7af,0x9c7eb2930e7a2e47d,0x421e023f00d18d4989,0xd1c945262825700c5,0x31dba931006906b]) (by decide+kernel)
def stopd8_46:=stops 40 [0x2fcb00586b9600b0f7,0x76009f0065a5f87d80,0x4f800fd2fc444017e1,0x1005f960028ff001fa,0xe00be9071fd7047f5c,0xf801952f800ca97e3e,0x5f9a0190f7425005,0xcb5c017e00664bf557,0x84bf22f004f917802f,0x330a3bc9cc013e007,0x6fae0070fb5c0801f6,0x92fd700586fae08500,0x1e600be1cd005f8011,0x41f7d0017fa8017e,0xc008586f801070fb04,0x801f6301003ac0122e,0x340]
set_option maxHeartbeats 0 in
theorem stopl8_46:stopL8 stopd8_46:=stopg8 (stoph 207 841 [0xd04c4841d043c9ab6b,0x847e8c90d86a456041,0xae936931813145a4c5,0x948ff08be0991fc6,0x450f143ed17521e824,0x1d743e3098d0522fc7,0xc0d498d0523007408f,0x72491168b2638e4323,0x32012486a4c79687c8,0xa4929ab24c884788c9,0x43d924e6a4931ab36d,0x5011e40ffce5841932,0xa8664c448184619692,0x41df1c9932d9613324,0x961ed179794995099,0x4b066c758c79309150,0x2132853f7e4cb143a2,0x925a10ec132c0b2912,0x80e3fbb8ba1d12ba33,0xb925c10ee4a44904ca,0xa22624241026449968,0x79133063265cb4d076,0xb4d105c133413324bb,0x61188636220821b807,0x2a00ec8125e120a11e,0x13744af04ad96fa679,0x2e096c078704f80362,0x99d099c099b099208,0xa4cf130a664883086f,0x4c2b1920c118a133e3,0x59853d8a9c09f41336,0xb190494d2684268076,0x175153c13ec2670bb7,0x2688]) (by decide+kernel)
def stopd8_47:=stops 40 [0x2ec1001475820138fb,0x7271f66801c3ec07a,0xd63f88f8fe23e00bf0,0x5f0012d2fc23c017c7,0x17e17200bf0025a,0xab2fc013193f00013f,0xe35a00bf42b005f002,0xda3f9a26d2fc013697,0x2ffc002fc006997e4,0xfc4f4017c55a3f9568,0xa009f0ab005e855802,0xf8f3802f84f4013c55,0x4017c19e00bf1b1005,0xf151005f8b7802fd0b,0x9c017fd8017e6ae00b,0x25182f45]
set_option maxHeartbeats 0 in
theorem stopl8_47:stopL8 stopd8_47:=stopg8 (stoph 274 2467 [0x2deac6fb34e4e26d45,0x4c1205a823633140e7,0xcb89b457295ec0e703,0x6cd5937e072b4fa3f5,0x642a9827f0e1039c04,0x5039c046c81cdb9ee0,0x364044913be60428cc,0xee7c57ac61a681a429,0x3c84ff014e008915d4,0xb6f8f653542aa92f9c,0xdd8b6f01275938ab20,0xeb0ada2140c743e509,0x61fb7808aee3c9f1b3,0x3813a1f304c50f77db,0xe8a0807ce13a83745,0xeeb171e6fa0d354282,0x34a5d1f58fd27143eb,0x594cd38455b0505399,0x442ae028301f406f27,0x4b5d608aee3c9b315b,0xb5d171d5b455f050fa,0x7661f8eefd924cad6d,0xcaa2b196d22b106e29,0x9ccb1b31590b55378f,0x16f14ca3ca5173bf75,0x6ad8856a0550b315a4,0x7412e8db4e8a1e2b59,0xa4efbac9644fdd628a,0x2ad885661f58292a8d,0x1d44a2b453653a29d0,0x7abdda2a06db249ab5,0xdec4a101c0f139d9cf,0xd2b5322b315f403c40,0x3750208f75986d743e,0x88268f060410cf2ebe,0x9fdbff7141e512]) (by decide+kernel)
def stopd8_48:=stops 40 [0x36e5021c6dca3038dd,0xc70fa940931f528e0e,0xca2c20fd4c2e65f4a4,0x90b1fe4247f2c4625e,0xe2312f65562fa4347f,0x7f2841c3ee502107da,0x51bf29d0837c40b99,0xc111897661220bf942,0x28bf744625f9189c2e,0xee50df977289176462,0x42e65dca1808eb1bf1,0xa5dcaf45dca0428eb0,0xd9c1732ecad47b9456,0x32ed70c894bb9521e5,0x8b997729524bb22517,0x4898ff2223f92b]
set_option maxHeartbeats 0 in
theorem stopl8_48:stopL8 stopd8_48:=stopg8 (stoph 79 2472 [0x170318f7e796e5b9f7,0x6ff017ce70234607fd,0xeb81ac0b01e816cffc,0xb6b82c63ff7fb310f3,0xa1700e64b00b3f59eb,0xc0808c03c0e1e40761,0x3caa21e62a180bae87,0x800f281d7609bf138c,0x77d0f8084243cf3021,0x10139b7f9b7d4321]) (by decide+kernel)
def stopd8_49:=stops 40 [0x22f8d0b996f2821cbe,0xf173585bca0ab2f655,0xbe9508bf9151fd7147,0x1fe45c7f95d8bf9508,0xc29cc17e609bcbf919,0x21e5f8d4982fcc6e2f,0xe30d871fe1ca60bf30,0xe3f4b181c7e984c38f,0x4717e1e26071fe6040,0xc1181c7d8568e2fc3c,0xbe10a6071be60e0e3e,0xcc17a609bcbd30b071,0x5e8d4982f4c6e2f429,0xa871fa1ca60bd3021e,0x4c261c7e986c38fd30,0x309871f86130e37]
set_option maxHeartbeats 0 in
theorem stopl8_49:stopL8 stopd8_49:=stopg8 (stoph 187 1899 [0x3f002d5823c2b02c46,0xa13685b26cce4da3e6,0x937cf937e80e01b936,0xcff8ffd93e936c726f,0xc3727d470e4fa4fadf,0x7002180327d26e026d,0x1f981d60432320fcc0,0xc9ba0dc9b908093d24,0xe4874868a7b93767ba,0xe3d37164de90e4de06,0x6c017cd49b7024309b,0x7a080f005909bf0308,0xb93783d83b210e1cc0,0x6138413821380137c1,0x20f6ae70e1b7f3f938,0xd271480923d0149a4e,0x619390138e138c3b6b,0xcf84d24e504e48f62e,0xa139813967bfa3d083,0x2738e66e10c01eb939,0x602c84e79cf9c21919,0x3a07393921388102c0,0x8649ca0d0c593a27b9,0x509d4059ba3274c274,0xa4dc9d809d709d609d,0xc09da09d9080c39eb,0x7fb0c05909cf09ce08,0x5277827742770276c0,0x2030a7]) (by decide+kernel)
def stopd8_50:=stops 40 [0x3015a38fd0f13038fd,0x374c1c1c7c823038f9,0xc17a6160e374214c0e,0xc17a63317a63217a58,0x4bf0f11fcc1f897eb8,0xb30b8e5f8568fe602b,0xf1860bf3070bb0460b,0x68c17e10a60bf3160b,0xe8c17e62717e61617e,0x61b17a61517a60517e,0x982f4c1f897a61317a,0xa6246cbd3015a5e878,0x305e9891d2f4c2e397,0xbd3070b90460b9279,0x10a60bd3160bd186]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_50:stopL8 stopd8_50:=stopg8 (stoph 364 2527 [0xdfec90e9b0f052736b,0xb8e77db94bdcdd2744,0xbe392bec58129c0865,0x39280591c2c10d8180,0x2dc84c1087067980f4,0x339e04ddc742c804d2,0x94607da1befb90458,0x624c51d2afbaebc64b,0xfdb7b2beb521509eb4,0xf80467d93eb121a91c,0xa84e7f498fbeb7f3,0x5911f347b7fa6f1090,0xfbf34350021f005f00,0xc88f8202f88fae366f,0xb2105026b7e120802,0xb00b234fedf80be038,0x86a2044000f437ed3f,0x400b210e7b7990fe7f,0x27d7b30b1b93e9d848,0xe7fc7fefd81d0fe90e,0xf3eb67d7093ef7e16f,0x99b8442324fafb91f9,0x127c7f9864fa41a51f,0x7dc7bee4b3651da555,0x21c7d27d9e34489480,0x78192d1e7efe8be766,0xd60aa0ccb1ac25281f,0xc02c88d9bf9ffdfd6,0x3768c7ef9cc4b42100,0x7d6fe7f090c1614a7d,0xd6f64b094c07e011ef,0xa394f44243228e9f75,0xe97ef73727da5a6f4c,0x21618129c0fc43b23d,0xfbe747e9afe27b4725,0xede6feb2d4fad10900,0xb3adeb79bd60164e68,0xf85b821f0e74fedffa,0x201649d10b0e337e02,0xd3fc42411838125d01,0x4003d06782200ff37e,0xf04a7408805927642c,0x6f4589189a59090880,0x2c58a11d2766b2f681,0x10fefec0aa8044d2]) (by decide+kernel)
def stopd8_51:=stops 40 [0x3138bd30b0bd3460bd,0xac38bf3028bd7460bd,0xb2f446c9bcbdac38be,0x88d97a237b8bd0a711,0x288d97a23621e5e8d4,0x11b1c7c88da61c7e07,0x11b1c6e88d9c1c7c82,0xa438bf11b5838dd085,0x4717a82a38bfa438be,0x75838d70a726f2dd05,0x5fc8f8fe14e98be0a,0x29ce17614e08bb0a71,0xcb70a7b05b8538c2dc,0x438e2fc29d616e6829,0x17a1a238bf0871c5f0,0x851c5f8d4ee2dc3447,0x8438bf5]
set_option maxHeartbeats 0 in
theorem stopl8_51:stopL8 stopd8_51:=stopg8 (stoph 151 1419 [0x20124e30c0119ccd37,0xe084e005109e944014,0xfe7f288c2888cf57a4,0x221036373281487376,0xd94749deb17e8ec614,0x21e9398141423e7cfa,0x43814167337dad3251,0xfe4e4005112ff38e91,0x2c803805f938603123,0xf80be77e51284f3e60,0x80f40fe0a380e5130d,0x9cca2709c01d07e73f,0x1441382136c3a2c8,0x387f7f5df459139945,0x7328a4fcd1450144e7,0x20a2a09f49be39903a,0xa7d3f928ac27b81477,0x50144e53ca2b0a2c29,0x38c13de103a73fcd14,0x3d20a0164ce62ca0e9,0xe65148ef3fbf7f4776,0x97e4e604dc00329ed3,0x9becc8a2e0928b417c,0x51788f9]) (by decide+kernel)
def stopd8_52:=stops 40 [0xc717a2c638bf8438be,0x530e37d30e10f37c58,0xf0e52c5f872a62fc39,0xf2463f872882fe4847,0x80e2bc384717f50717,0xdf4c7071f60930e3ef,0xe27d30a1c6fba4c38,0xe4c7071b60930e36ea,0x44c5f541c5f544c38f,0xf4a61c7d103a61c7d5,0x3aa61c77070a61c7f0,0xf45930e3fb8261c771,0x4a3fa63838fa049871,0x38bf2b71fcadc717f2,0x60438fb2c2071fa226,0xee68b0e3dcb1c1c7d9,0x2cb071]
set_option maxHeartbeats 0 in
theorem stopl8_52:stopL8 stopd8_52:=stopg8 (stoph 159 2608 [0x1c0f759058dd830194,0x5924c40fcc3089c0,0x9842818f3089c0c070,0x59cf366aecf373539b,0x5a4f3e708a466cd204,0xbc66a5dcbfa0a5cef7,0x6b9afe33d34169a965,0x6516f19a99aee33941,0x2925eebfd06a00c840,0x8b835126147a069e38,0xbfd07231908624a3e9,0xfe83918c8434f60518,0xaf7104a1154dfea7b5,0x8d3b631e6d09216c5f,0x947b30b340d2a1e6c1,0x32a962fd084c044101,0xc452255861525fa10c,0x5043eeb9383a6c0200,0xb5d93a1d89a4dfdc34,0xe567b0f0871763e7b,6]) (by decide+kernel)
def stopd8_53:=stops 40 [0x89f0bb1c5f965838d7,0x4a8e2fc3f4713e1763,0x951c5fc948ff24e3f8,0x27c8bc713e33238bf1,0xd438bf0d51c5f1398e,0x37c41c1c7d821038fb,0x71762160e37c21440e,0x821438eb180871d648,0xf9f98ff2563ffa1c5d,0x713e17238bf12d1c5,0x4f8d68e2fc98c713f0,0x4c717e26e38be5c51c,0xbd0ab1c5f89e8e2f83,0xb0e2fc61c717c15638,0x47f1eb105e961eb2f7,0x21eb2ee4b]
set_option maxHeartbeats 0 in
theorem stopl8_53:stopL8 stopd8_53:=stopg8 (stoph 147 2106 [0x2d26d27a026f826f06,0x8023c0a84f49e909bd,0x27b0292427ace6927a,0x904369c91708fc27b4,0x20ff1606b14a3017c0,0x3b052416da8c07a024,0x78826fc07c080ea060,0x28980d50286827c82,0x2ec301145423bb020,0x4d2594981496632928,0x9e0176149c146e604a,0x158066050d84f98e94,0x3e82bca5029e452705,0x9c22e19a780c214381,0x4fa80429cca380a4f3,0x3fb6d38fd2061850e8,0xb69b5ce9e494a27aec,0x29a5cddf4a2c0a1e1d,0xe94427b622f69b4a50,0x5e6bfbaf9921271ebb,0xdfa0ffa8f1fe619b84,0x1e529803b80e52906f,0x2950efc1300a523d97]) (by decide+kernel)
def stopd8_54:=stops 40 [0xa2fdd0f597e3d670bb,0x9039561c240e5d8f58,0x67aa98bb207e05593a,0xd8708f497640e9851f,0x5593a8f495685e3d25,0x9851f725e98bbe03d2,0xe1e05793a87095e3d2,0x1fc387216e58384b70,0xc384417eb8384bf931,0x14b70e1385d870822e,0x41c25f870ce2dc3842,0x3af821795e1c228bf7,0xc28efe098e1d60b826,0xc6f675f02a14c75f04,0x105fae58feb923ff04,0xe057f0385582e055f0,0x1c0a84ab5c9]
set_option maxHeartbeats 0 in
theorem stopl8_54:stopL8 stopd8_54:=stopg8 (stoph 106 2643 [0xa79b71cdf6db3d47f6,0xd409e6ec0d401341b5,0x81a8531c7470214e40,0x3a9cdbeae49ba6df10,0x1602f8b7f36b68d1e0,0x84c2abcb02aa1a4fa0,0xb1f8981280df00887a,0xbe15d9b233f11bfc,0x28c0be0fc56f904128,0x26d1ede4d9f680d404,0xe48280a65798bff7ff,0x610f28f69be48280a6,0x3202adf]) (by decide+kernel)
def stopd8_55:=stops 40 [0xb2bd72f815fc0decab,0x57f0c85796e057f056,0xf085e057f01057aee0,0xfe138afe0b0af35c0a,0x4998fe593083f55b47,0x51de98784bf1954c5f,0x26387dae0498fb4d98,0xf5c9851beb9d2637d7,0xd1317ea9317c39a98b,0x6fa61070fb049841f7,0x1363d84da62ed30814,0x98fb180931d6989176,0x930a3ac1269c7d9a04,0x98bb2711ec9c531760,0xc5fa612d2f95bc7ff4,0x404]
set_option maxHeartbeats 0 in
theorem stopl8_55:stopL8 stopd8_55:=stopg8 (stoph 209 2657 [0x8c6f9e4d94c81fe9b9,0x14ce347eede5330532,0x9a8d7eb29a437c94d0,0x194d27ba103183b172,0xe93593ac0b31a8059f,0x94d877f494d62bebab,0x19ab94d801e2331ff9,0x8279e1fec5eceb4a6d,0x72529bc29b8773b29a,0x9b8efddca7035d5c06,0x3af7f94e214e29c02,0x3782c7f7fca730a722,0x77d70308b6e1d727c5,0x903561035001cc29c8,0x80730a741df1d0f200,0x760a7515f30e401206,0xa780a770a710a6b0a,0x7b0a7a0a79013400d4,0xc07300780a7d0a7c0a,0x40a7e17f00ea3059f2,0xc5a31de4a7f0a7a011,0xc6400a7b0a80011411,0xc0a82052a04169015e,0xd817c15062bede84a7,0x7400be02db09703ebd,0x81277ff5606eca7d0a,0x5a52eca7e00be01d5e,0x9b0678d773340957c8,0x1b7c08600be0a72352,0x55be043149fe90154,0x421494e62aee67fa4,0x9253f84e9021450dbe,0x54002d30ed2ef36]) (by decide+kernel)
def stopd8_56:=stops 40 [0x9317de1317e986bcbe,0x5f8b8a62f82ad317b4,0x7a97c983d4bf0cf4c,0xbf25b4c5f8b7a62fd3,0x4ec44cbeec98bf8498,0x47f9351fcb089883f4,0xf113385d821132ed5c,0x962bc44c517ee844cb,0xe2ca589f1652c5fac8,0xda5f161ff27cb0ff97,0x63072fd734b17e1462,0x8feb9a3f960a3107e9,0x60828cbb0a3105e983,0x585b9a0a32dc28ce17,0x428c517ee828cbf0a3,0x595083f4b079883f]
set_option maxHeartbeats 0 in
theorem stopl8_56:stopL8 stopd8_56:=stopg8 (stoph 195 1447 [0x2c4c7565408ccd5ed,0x23c63abc73b74a6715,0xa4a8205a79ba5340a8,0xc653cd3cdaf769feb9,0xd297414a573994ac00,0x45e5314d8be4a831de,0xa142a10d737af3afe9,0xa870a8601482d2a182,0x7fff4a872d6718b64,0x20f71c39dfbafd2a14,0x9f7eeb2703183b172a,0x448ef8e4ab4f9da3d4,0x4077e95165b7654505,0x54700e54690e54600b,0x2a3c05a01ea8661f92,0x4c2a482a4401002a40,0xa95010d152a50072a,0xb7ca970a960a8f0a89,0x225aa9520151433579,0x45aa95321530152c15,0x423ebf95265b4e3952,0x6ca9b0a9b0a9829953,0x88fafe54f054e854e1,0x54b80a8054a16d254d,0xc60ef5fbfa54d854c8,0x703d3727d78c9f45c0,0xaa20aa10aa00a9f01,0x9fc9b45ee8caa40aa3,0x372a982a94d64]) (by decide+kernel)
def stopd8_57:=stops 40 [0x107a96d420fd2ca8bd,0x8882f4b0b5883d4b6a,0xc96e820fd0ab105e88,0x41fa5841c3e4b02107,0x8587a9a2c20f53458,0x583ec41fa5844e3f4b,0x582ec41ba582ec41fa,0x58407e9ba58407e9fa,0x1fae8b083f4407e97a,0xa2c08f32c48bb2c205,0xb0fb0455960fb04759,0x1762225811f617608b,0x412a7d820fd2ec4441,0x960428eb0412a5d960,0x9c2ecd16387996f45d,0x6703f4bb111385d85d,0x765f960d32f4e04a97,0x341]
set_option maxHeartbeats 0 in
theorem stopl8_57:stopL8 stopd8_57:=stopg8 (stoph 325 2555 [0xaa80aa71a1cec1703d,0x1225501fa1ee55498c,0x55500b805350b5a5b9,0x785570556855605558,0xa1d8b953e7b28bfa55,0x4de58111518095607e,0xf45f9f97d2ac42ac03,0x93eb2a340fd8172a80,0x7a4f357d67e7fd17c7,0x3eb170fdce648b9542,0x44a5471eabca5511eb,0x30555055281a306956,0x6305590f6ce558006,0x8bbdca547812785598,0x956c3d956a156833eb,0x4c630d1cc7b3956e0b,0x5031b3bd9562155615,0xa41ad9cab835ca9002,0x57200b07daa55606e1,0x1288256001181fc069,0x55a069deb7b465488,0xf957615746b7b4655c,0xc3493580da73e2e2fc,0x2902e1fc84caad0de1,0x4a4809f976bc654901,0x13972ad4f79f1767d,0xa02c1e93f4aba3580b,0x27e1fd279ff4995767,0xaf07b2a4cd4aae35f3,0x2a50094ca4aaf25672,0xf82af4026c67d72ad8,0x9856084f2b002afc2a,0x50ac419e5618561055,0xf4036300b60ac60ac,0xd03bd4a96028e0ac20,0xc80ac70ab400b61503,0x65005b0565056498ca,0x55a80810566056585,0x5619c959c159a2a564,0x5c15c0acf150330e3c,0x300672b4067e4ac93,0x79672b482b102b447b,0x672b382b4c02d83795,0xcad501000ad4031535,0x3958a020063e4ad619,0x56b85650ce8f81805,0xaf2064856c8030856c,0x20030856e056d856d1,0x14905438563006481b,0x6c2a0308f654b818b0,0x856b9abd95a0159615,0x5c9eb95ba15702a55b,0x5d9d9d547cadd3]) (by decide+kernel)
def stopd8_58:=stops 40 [0x33d4d07e93e682ec9f,0xb3dcd160fb3dcd160d,0xb2dcd160bb35cd160b,0x1fa6b9a2c1fa7b9a0b,0xa7458f73412a5b9a2c,0x6e6bc163dcd16147b9,0xc3dc444b2c3dc2ed61,0x3625e84aac2dcb04aa,0xfe707e93e177389f2c,0x254bf2cb9e5f92c962,0xf1fc9647f9371fc3ec,0x4f47f93b1fe4e47f5c,0xc4442ec9f1110bb2fe,0x8a2fe4fc7f0bb09527,0x5dcb17e2221fa4f85d,0x92dc44434cbd2fd1fd,0x2543f4bf11111]
set_option maxHeartbeats 0 in
theorem stopl8_58:stopL8 stopd8_58:=stopg8 (stoph 84 2759 [0x3fa0ade383ad85db9f,0xa56e8cee05682c4ad0,0x93daac3bd95c015be5,0x8adacbb5e76e7ede0,0x521b28571857106e57,0xb4b41421b5d98f052c,0x2b80b45f52b781702,0x68f6aa4d9edbd670ff,0xf4ddac06805720a12e,0xb3393b69932b982b94,0x969e95ca307fa36b]) (by decide+kernel)
def stopd8_59:=stops 40 [0xf4bd9411fc2543f49f,0x95147f962b92fc2ac3,0xb8d884a97a5d63f960,0xa2fcae4254bfd412a5,0x17458f72c1ea5f84a8,0xa3fca18fe2a258b715,0x968428ff745851df28,0x762f4b76147e96845f,0x9768a2fcbb4b0a3fcb,0x2a71fca9c517e5da3f,0x687dcb79491fe51c7f,0xfca78ff29a3fca58fe,0xa9532dcd21396f2a23,0xf2b23fcab8ff2aa3f9,0x1b38feaba3fcad8f]
set_option maxHeartbeats 0 in
theorem stopl8_59:stopL8 stopd8_59:=stopg8 (stoph 119 2790 [0xdc7a9bca4f9992a936,0x86966d90e23d6b24ba,0x74da4aaaba676bcf4f,0xd195ee5f33a8298332,0x1f329387147cdf6521,0x74ee0a70a5a5b6ce42,0x3b84ae03fe0d6f4dc9,0x8f669b66facb4167d7,0xed7642438991e6725c,0xb6abe83ff024e09143,0xd7a6af68a1e4f936aa,0x57d7e6dd7e55e5ce1f,0xab71895e2388006bd3,0x1ae51]) (by decide+kernel)
def stopd8_60:=stops 40 [0xa2bc666717e68664bf,0xe3fcaf8ff2ba3f8cc8,0xb08feba23f9be8feab,0xf2ca3f9828ff2c63fc,0xc9cc515f2d23fcb38f,0x5fae17bac7f843e62f,0x58be5d58994ff5c2f6,0xe0558fb5d5841fa4f3,0x5f986d62fd756387da,0x8c97f590c4bf111ac,0xbfac3c25f8e6d62feb,0x17b1fc5eeb17f595f4,0xb2feb1fe97f58994bf,0xb0558bbad2da5fd696,0xad60bf1958bfac70b]
set_option maxHeartbeats 0 in
theorem stopl8_60:stopL8 stopd8_60:=stopg8 (stoph 165 2797 [0xa23d7a7c66edd7e796,0x460b02e7aedaf6b00a,0xf26c08c2d470e9b720,0xbf27980de230230b71,0x7c9b2fc1d9921d36e4,0x14ce4db317a3216d0c,0xa44d6258db7376fd70,0xa047fe6ddff3245811,0x3402a86d2573626930,0x79facf36607e94f302,0x4e9484020021d2c188,0x100c60da30e483b32c,0xa9108604680550da8a,0x1165bc08b006319ea0,0x234efede0458481200,0x3f7e0459aa20d02c10,0xfdfa3d410b783011a0,0xf8815433d81163238f,0x418b3a9a16f43b1ffb,0x16fca5822df0c4d3]) (by decide+kernel)
def stopd8_61:=stops 40 [0x9617e6ab17e10b58bf,0x8517eeab17f5a717f5,0xd5c8265f86a8a997d5,0x9f61aa20bd5c1aa20f,0x97eb8354e1f6b8106a,0x98fe1aa3c25f8e686a,0x7e1aa70bb041aa5da0,0x3107e86a8a2fdd06a9,0xb5083f572a107eae0f,0xeae1070f95c0841f2b,0x1808eb5c48bb102325,0xdae0428eb042325dae,0x84b4bf382325daef45,0x8c96f2e23fcb78feb,0xbf5c35e5f88cd82dc6,0x1192dd706997ab821c,26]
set_option maxHeartbeats 0 in
theorem stopl8_61:stopL8 stopd8_61:=stopg8 (stoph 160 2825 [0xaa09730b80736269,0x7e948b8273c0f8408d,0x3851f3660410cf3660,0x3fb16c1fd3eb23a8af,0xb475942021cc42483a,0x1163357108ffcc83df,0xdbec811580da1434b0,0xd261159aba85d66dc,0x9a6e2fef9f1fe648b1,0xcdfb37f59c22fdf9d1,0x85b5dee9f9f7b69717,0xa44241fbf603ae2f9c,0xfcab98e518c6310200,0x37780d11a83410d503,0x806f0985d0f0b8a106,0x7084203080120f2a81,0xb8478ff20ee64b90f1,0x287b95f5b99ce3bc04,0x1cdde739510fb4d209]) (by decide+kernel)
def stopd8_62:=stops 40 [0xa917cba917eb84f4be,0x5f88cac2dd705597ab,0xfd2fc444c34b75c80a,0xcb8fecbf5d2e65f2e2,0x47f1194312dd71fd97,0x11fd7762f57422fe5d,0x5fae3052fe5dc7f55,0xbf169105be2105be21,0x5362fc3cdb17c37220,0x6c7df46c5f8b5b62ff,0x990497e21b1c3ec108,0x7e2102cbfe81e65f87,0xc3ec1079883ee5e441,0x83ccbb40b1fc3cc41,0x45fba0f32fc3cce176,0xb2a20bf0f31]
set_option maxHeartbeats 0 in
theorem stopl8_62:stopL8 stopd8_62:=stopg8 (stoph 204 1485 [0x2e593001e65850c4f3,0x273d2c9c01602be0e6,0xb283de657b9cc12d0b,0x7a3d71cc7ae09e7cc,0xa0b290bfe65939e965,0x62073f6d87cc0f10b2,0x3e60459ef3481186b9,0x77fb296567a6fa0e1a,0x5a05958081957af65,0x6868b4713909de5960,0xf8bd5cbd971e597059,0x7024067d67b5c742ea,0xc434b303d2cbcb7dbe,0xbd334de52cc801dc2c,0x595869bca4fbf72c38,0x59f40b800a80d27dc6,0xec1b4e59988cb2c25f,0x3101cb2f2db3965a10,0x6c5966600ce556a9cb,0x900e2e5971290ee1ff,0x26c06f058bf5521659,0xa9afc93e6f5cb342df,0x2cc4a77feff27d1659,0x9b009b1ce22cd4017c,0xa30b3205966e3ffce5,0x60994099335d9f3680,0x52dfe4b3935cb38013,0x96745ba7e7cecf5c99,0x27d34b3939e64feb]) (by decide+kernel)
def stopd8_63:=stops 40 [0xb2f89dc415e4ee20bf,0x206acfbe83565faa1a,0xa8bfcbf1035670fb04,0xaa2fd504a97fa9517e,0xfde8a8bf544125f8b5,0x5f877aa107f985420,0xa20bf545ee20ff0ef1,0xaa1070fb04a841f65e,0x97ea84583fc62a107f,0xe1de3f877aa2fd52c1,0xfe5faa2f72fd511697,0x76095176a8bd4bf546,0x7eaac17e31517ea8e1,0xd52c2fcd2a2fc21551,0xd50a2fdd2a2fd54e2f,0x1ad105e9f6882f]
set_option maxHeartbeats 0 in
theorem stopl8_63:stopL8 stopd8_63:=stopg8 (stoph 346 2875 [0xf0b47d27eedf17feff,0x6e589a4f3c3fd8bf6d,0xbb63bbdbae02a80339,0xdfc075c14018f05dfb,0xeb9e287fb6ffb084c3,0x847e1bfbe8b26c6180,0xda8fd64a744b738b9d,0x89c6c4f93fd926fed3,0xc950b18164014614e9,0x26ec0378cfbce6fdfa,0xe2fd62a143fd846a31,0x4a04df4dcdf79d19a6,0x83a39bb1a4fb2e41c6,0xc846e4393fa6f2e4c3,0x88a7b7846613ce0378,0xf02410420379cf810c,0x738b629d0470233405,0x5a301e80908c08646,0x82c4fe9bcb94e8239,0xc80c0a31982688423a,0x21ab095946b138b02,0xe0e6ecb12abab1144,0x7b65cec4b9a31b1113,0xf2e210c993ac4a5c9c,0x9e1fec07018dc8f066,0x4b446e2c06f31d851f,0x2cd7380de5051c9e76,0x37eafa017cefc32203,0x80379d4280c8718164,0xdeacc4c059011e802f,0x6a7e701bc6028c2cd1,0x3f86460b017c6028c,0x400de1de39fd62403d,0x9cb5478ab39047c00f,0x916cda6ea125b43167,0xe72e1312766f69eeb4,0xb33702c82605186226,0xd3a3938b64b85692f0,0x4fb12c96eade72782c,0x96e99d747c1670ff6,0x7bd101cf45922fee37,0x9b4f8c917102026ce8,0x7b6b3]) (by decide+kernel)
def stopd8_64:=stops 40 [0x42ff510497fa8bfcb7,0x88ea107e985882ff57,0x7fa841c3ef502107d8,0x6163f8897b2fc97441,0x4296fa8e177a81176,0x45fea25d2ff54e2df5,0xbd2eb105fea145fbad,0x952dcae4417e36220,0x8404a9f7d0254bf16b,0xc420797e20e04a9f60,0x20bf16f105e9be882f,0xae9882fc411997eba2,0x74c7f2331fc1741075,0x1083ac4122ec1742ad,0x821138fb340841f630,0x3d082ec1081475]
set_option maxHeartbeats 0 in
theorem stopl8_64:stopL8 stopd8_64:=stopg8 (stoph 312 2919 [0xafcecfed38b881247d,0x67a66e2e90af2cb8be,0x85e5e527d951f0b6e7,0xe94ac0125133f39b53,0x9106764ba42f2b332,0xbc020a10f62e996fe7,0x83ece2ea0c07612b3,0x8f81d8016c3dcbdca1,0x71028676c7cc4984ce,0x130da48a66702b4a71,0x52cf2b3f3cb8baa524,0x47259f59c426f28bac,0x29633ed24fb4fe8b07,0x7b440b2822feb5bb78,0x21b7ae6d3b2bdb67d6,0xfcdf59ed8059c9e54e,0x7e80de4b81442be17b,0xa3fb0230f7901bce71,0xb67f49a44b239ebfbe,0xd03b5c5dbec5fbae4d,0x9ff73c1e77672fe555,0xc42ef6103d8d753ccb,0xb01ec00c2048e1b6f5,0x4bc97e61a018467951,0x52fe9f9360338ac69b,0x9e35e22176c60184e6,0xc710200bfe3196aa12,0x5c57b4f22e0d280238,0x9e33104d8306825d22,0x3f049cd7834b0d68e,0x103f0033009b8c7117,0x1f80b81984a2e2ef08,0x9503cf8decbb5ce6b0,0x33cdaf4e0600cec68a,0x7386983381c25bd77b,0x822fc0708a382db277,0xe21420708137803085,0xbe6ce68a4553b6a9c5,0x319ff02f0a53f069a4,0x4f334d04e00178440c,1]) (by decide+kernel)
def stopd8_65:=stops 40 [0x2fc41c9c7d9a1070fb,0x5fa9a8fe3063f8c188,0x417e17220bd1025a,0xa5f881af2fc415597f,0xde0417e10e20bf34ae,0x9082fa9082fc4f4417,0x4bf0cf105f8b8882fe,0xe1082fc544417e203d,0xccbb0dd245d8b3882f,0x921792ec2049176484,0x59762c248bb2419a5d,0xd8c2455891922ec909,0x5921455929c5d9a245,0xe5d9a0410e7dc0045,0x84dcbb34084dcfb041,0x6810699f60]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_65:stopL8 stopd8_65:=stopg8 (stoph 529 2744 [0x85e7040d027209f976,0x38265c1806804f2d80,0x88372e2c9717a01710,0x1a013279767afd632d,0x782e5c61e9708338b8,0xd6724b623d16cf4e20,0xf1922e20804d9cb633,0x813f2ecfd1767264fa,0x8bfa5c288c5e93984e,0xb693eca5b202eda585,0xc0bd473e709d866cc,0xa5b281a782d9c5f997,0x51013b82f7f81447,0xc686e1a792e2f58209,0xe7302882e388717e65,0x9814453b38bd60b971,0xa5813c8cda4fa8d9d,0x1187a2c0d60b872dd2,0x5ebdb676655e1cdb48,0x2017fecbccb660b3a0,0x1005fece5f81840b97,0xb930de5c90bf97220,0x6600800b950b94010b,0x226fe489021663bfc3,0x2c2e5837957c16fc17,0x2df42e602c742e5c04,0x6c1736065cd04f2e64,0x7017e302002e443783,0x3a4b2de803742afc2e,0x10001f6173c163c17,0x4201ba1740173e1722,0xbd00dd3185b8174417,0x7fd7cba50ba40ba30a,0xc2e9867973e0bcb921,0xee4856bf81a2ea02e9,0x6fe162e17521d957c6,0x7821817561754174c1,0x2ebc2eb82eb42eb01,0xafc2ec803f82ec42ec,0xda00c785d98cf2e982,0x20c2edc2ed82ed4965,0xa601fc65d005c986f0,0x6140bb925977033cb,0x1d82eec0cbba0b18,0xbe05e5bd05de86f2ef,0xcbc10bb40bc00bbf0b,0xc325831e1784019e33,0xe02e9c179bc3c0730b,0x2eec2f142f10033c2e,0x642b0018540b742f0c,0xbfcb2f202f1c2f182c,0x485e285e205d085ca0,0x92045e5003985e505e,0xe80f2c0f909e03c1b7,0x685d69765e605e5858,0x76065e4803b05e705e,0x442f4037979e00ea17,0x2002f4c2c782f482f,0x179201c4176c17a823,0xd82f2e882e543780f0,0x782f582f54965e485d,0x3882f5c2b0418580b,0x5003c0bfcb01cc2f60,0x5e1807285dc85d405e,0x2803985eb05ea85e50,0x5ed05ec80fb391f407,0xe500a609e5be80898,0x50baf0bdb09f2cb1a0,0x750bc30bdd0bdc00e,0x2e64e4bdf00a60bde0,0x5e605e305d50cf2e8c,0xaf91e430b85ef05eb8,0xba409e5f005c005909,0x75a17c2178e33cbab0,0x8c4750c3017c4176c1,0x656205c0856119fa2f,0x85f305f285f285f207,0xd785f485da05f405f3,0x50bec0beb35545f505,0x797dc17da33cbe50ac,0x81c97de17ca33f1cb2,0x5fa05f985f905f885f,0xba50b9a0bf519e0638,0x80bce0bc80bba0bb00,0x61e036702df0bdf0bd,0x8c3bed5c8524716048,0x17de17cc1704164615,0xc001b206d005d80252,0x7b4f23091943198a97,0x85fc05c285fb85fb0e,0x217f40a5fc831c8320,0x7998c50f69101e606d,0xb0507e56631c05f180,0xf418e8146400bfc0bf,0xca0bff052ff805782f,0x19cc000ac70a]) (by decide+kernel)
def stopd8_66:=stops 40 [0x8eb340a71e60834cbb,0xc022acd7804759a042,0xd821e72ec14e08d3ef,0x4bb042e25d829c30a7,0xa71d60a704a9f6086c,0xa70a3ac33c115619e0,0x50851d60861c51d60,0xd8b382147582ec28eb,0x7d1663bbe8bb35ff45,0xb97df45dfa40d2cc77,0xea71766bd177e9634b,0x85d89b9c2ec21ce177,0xe7385d9a3938f30d33,0x1fc6c4e1762e270bb1,0xacbf9831fe6047f97f,0x4b4fccbf9851fc4b4f,0x9871fc]
set_option maxHeartbeats 0 in
theorem stopl8_66:stopL8 stopd8_66:=stopg8 (stoph 237 873 [0xacd7cec6cf24a30046,0xc0219d9ca5f2124a,0xebb9d52f94e4aca064,0x85ff85fd832105f30d,0x832185f386011ae565,0xc001f7456605fe85fc,0x1054be8396f5cfba54,0x241c2e182a04268819,0xc05053010e4c03057b,0x301c14c0606400a590,0x2db8672fb030202fac,0x18300c3024672b287b,0x117da1daa6048ec230,0x413462a5f71cb7ae76,0xae33483b28a970e150,0xa392fbc6a16b4e56b9,0x7bb066a0bf20c0a0c0,0x686061c981678ed794,0xe4df57b26070337060,0x1e41a8530283028e65,0x418224a1b70c982018,0x5ea98280f741826182,0xac2fcce60d5eb9937d,0x456c0ce51ef019b019,0x73f9ec2d33ebf2ce0d,0x7260b01b71e3ad982a,0x261687bd066d1197e8,0x299ae60b9295b415b,0x5fa81b79d79d74af2,0x5be60c056d03dd0337,0xcc1a29a7f998321710,0x39934a18365be60c0a,0x64d316faba4c1c0b89,0x260d860e96ff32e28e,0xcab67759f36fdb8b4d,0x6e3fa60f01f68aedbf,0xc76d37c8a485019367,0x5a493167c28b0307]) (by decide+kernel)
def stopd8_67:=stops 40 [0xfe6347f98b1fe6247f,0x1a597e33e3fc019f2,0xc78fe3f23fc01f92fe,0xf32a3fcc98ff3223fc,0xcd21596f3323fccb8f,0x9b1fc6bc234bf5411f,0x39ee6a716e686b4b79,0xb9a0851373dcd04284,0xee68704b73410a1a67,0x4397e4d610e5f0e08,0x2fc21d52cbf4191ffc,0x9684af087145fba087,0x5f89bee2f8d06897a6,0xdc517ee84dcbff026e,0x997e6f23ff80d32fc4,0x1d06]
set_option maxHeartbeats 0 in
theorem stopl8_67:stopL8 stopd8_67:=stopg8 (stoph 150 3104 [0x62e26a5db9b4927693,0xd655c8c691068f31fe,0x8d20082613143d9d0f,0x27e5d5f0d243b4e3d9,0xbb7aab918d26730be0,0xdacfac5c4143981a00,0xadacfcdbd34fb4b53e,0x5684e9f7744fde3fa,0x80ad09ed5620a81b80,0x8c2416a5956d76aaad,0xc220104f0109079985,0xa20b0ac37102fa1813,0xe66352035b03518d6a,0xc7ef0566dad9f13eb4,0xe0194566cdbc5b71fa,0xb1e1a94a442cf99e76,0x5422ee66bfa9159ab,0xe6cf9f5f3adedb5]) (by decide+kernel)
def stopd8_68:=stops 40 [0x12dcd0f396e1a628bf,0x5b9aec5f9a845f9a1b,0x6f99d1fcdb47f342ce,0x5074ae13d99f2e9074,0x17f48954bb4171fc4f,0x524212f905e917d4b7,0x7547fa5b8bea44aa5d,0x66842acbd0ab5d52f5,0xf42ae68cbd0ab4212f,0x616e38338b71110ab2,0xce11a5f0d8ac2dc79d,0xe2a39c5786784697e3,0x7f0cf1852fc5c4614b,0xc33c254bf3ef1fd61c,0x38bf9c7065f8a8ce2d,0xbae3f9c18febaf]
set_option maxHeartbeats 0 in
theorem stopl8_68:stopL8 stopd8_68:=stopg8 (stoph 156 763 [0xc021ed1f9b3327e567,0x1adcc7f9dd8b4e534,0xb8894dcd1792b841ae,0xce4ee9f4facd9f1d32,0xfbf895f26179cf31ae,0xfb2ca265646180a934,0xc3e4a4acec9bbe71cd,0x44e18623a3c7035e9c,0x252c72e381af807f99,0x869e2a18784d9b9e57,0xce63c7035e94fc9495,0x504b28c330c321d2e3,0x4689935da546be3994,0xa28e53ca98682b7755,0x58eafd5431009e3986,0xe986c73c726a34cddd,0x489861b96d34da5939,0xd2366861b8601848a0,0x8100834180e7a60302,0x8720bc87e987018121,0x61d1ef26e527e4ddb9,0x33e327d6]) (by decide+kernel)
def stopd8_69:=stops 40 [0xa694bfed38bf8538bf,0x28af744ce5fcd38fee,0xe4ce3f93387a97e1ea,0x9764bf743be5fcd48f,0xf16f1df2fc5bc515ee,0x6ac7f16f5d92fc77c7,0xc3c22fe6bc7f9ad1fe,0x17eb1228bfec30e5f8,0xbfed08bf41b1fd06c5,0x517e1d30851fe2cf08,0xfa0517fa210a3dc3a4,0x117f0872c51efa0516,0x7f08804bf0e91fc3a6,0x81df40ffa2116fa211,0x10872cb7846e25fe]
set_option maxHeartbeats 0 in
theorem stopl8_69:stopL8 stopd8_69:=stopg8 (stoph 322 3131 [0x698b0528d74d3d76c5,0xb36a63fe6cd34a33,0x74b3d74f3ce17e8cf3,0xff106ce7e811809660,0xe9d31ffa0461ac4b40,0x2dae9669f480405901,0x4a7d00bdf3cc14c19d,0x536a790f980c63312d,0x96c08380380c60116,0x9e442045948f7c0e6a,0x6cfad9be59e5ec08b2,0x67ccfd66df26fdd76b,0x2ff19da5e4bff6db0e,0x4d394de4db23d832fc,0xdf4bf97b4ecfe36e5f,0xb5772fb6ce7f1fb38c,0x45b7cf65a733cfd95,0x34cd16567ccdb822a1,0xba5571022a2ba99e7d,0x600323a10a1b7e78ac,0xa34b6edd18124022a0,0x30dbdb1599713db822,0xad8cfff432fe5ecba9,0xce812dc10740f3f689,0xa9e69e1a54ba1f001,0x7f883c1be97f9fb2c,0x7e3fe65ffb0f2d625c,0xd843d73f371939fd38,0x539453625ffa2b4b9f,0x818e760e720972083e,0x36564408a8b2a463e0,0x1086c170822a73c5e4,0x4540c08a76edc50248,0xf1cec1ce412e810800,0xc1151a5875534858bc,0x10841458db86ca4cad,0xe7982927511ab712ec,0x6dc51699b6e1b0ad1,0xbc0422318b4b843b0e,0x169c4]) (by decide+kernel)
def stopd8_70:=stops 11 [0xa2fc53c517e2cfd8bf,0xd853cbf251145f9c08,0x944bfec7025f8a78ff,0xd98ff3623f9288ffd8,4]
set_option maxHeartbeats 0 in
theorem stopl8_70:stopL8 stopd8_70:=stopg8 (stoph 85 3158 [0xe5b8c76bb34d815b0d,0xb133ae0378dce30093,0x789fa4b76b819642e5,0xcef6ca3f9d9e9cacf0,0x9f07d737f6070e7852,0xf21e93e2119ef3a334,0xbca6d8f9e6180e0723,0x12f410900c1001c001,0x66e0378cad89d45812,0xf719b27f901c037d71,0x19fd17cde96794d]) (by decide+kernel)
def stop_d_8:=((((((stopd8_0 ++ stopd8_1) ++ (stopd8_2 ++ stopd8_3)) ++ ((stopd8_4 ++ stopd8_5) ++ (stopd8_6 ++ stopd8_7))) ++ (((stopd8_8 ++ stopd8_9) ++ (stopd8_10 ++ stopd8_11)) ++ ((stopd8_12 ++ stopd8_13) ++ (stopd8_14 ++ (stopd8_15 ++ stopd8_16))))) ++ ((((stopd8_17 ++ stopd8_18) ++ (stopd8_19 ++ stopd8_20)) ++ ((stopd8_21 ++ stopd8_22) ++ (stopd8_23 ++ (stopd8_24 ++ stopd8_25)))) ++ (((stopd8_26 ++ stopd8_27) ++ (stopd8_28 ++ stopd8_29)) ++ ((stopd8_30 ++ stopd8_31) ++ (stopd8_32 ++ (stopd8_33 ++ stopd8_34)))))) ++ (((((stopd8_35 ++ stopd8_36) ++ (stopd8_37 ++ stopd8_38)) ++ ((stopd8_39 ++ stopd8_40) ++ (stopd8_41 ++ (stopd8_42 ++ stopd8_43)))) ++ (((stopd8_44 ++ stopd8_45) ++ (stopd8_46 ++ stopd8_47)) ++ ((stopd8_48 ++ stopd8_49) ++ (stopd8_50 ++ (stopd8_51 ++ stopd8_52))))) ++ ((((stopd8_53 ++ stopd8_54) ++ (stopd8_55 ++ stopd8_56)) ++ ((stopd8_57 ++ stopd8_58) ++ (stopd8_59 ++ (stopd8_60 ++ stopd8_61)))) ++ (((stopd8_62 ++ stopd8_63) ++ (stopd8_64 ++ stopd8_65)) ++ ((stopd8_66 ++ stopd8_67) ++ (stopd8_68 ++ (stopd8_69 ++ stopd8_70)))))))
theorem stop_l_8:stopL8 stop_d_8:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_0 stopl8_1) (LevelN_append stopl8_2 stopl8_3)) (LevelN_append (LevelN_append stopl8_4 stopl8_5) (LevelN_append stopl8_6 stopl8_7))) (LevelN_append (LevelN_append (LevelN_append stopl8_8 stopl8_9) (LevelN_append stopl8_10 stopl8_11)) (LevelN_append (LevelN_append stopl8_12 stopl8_13) (LevelN_append stopl8_14 (LevelN_append stopl8_15 stopl8_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_17 stopl8_18) (LevelN_append stopl8_19 stopl8_20)) (LevelN_append (LevelN_append stopl8_21 stopl8_22) (LevelN_append stopl8_23 (LevelN_append stopl8_24 stopl8_25)))) (LevelN_append (LevelN_append (LevelN_append stopl8_26 stopl8_27) (LevelN_append stopl8_28 stopl8_29)) (LevelN_append (LevelN_append stopl8_30 stopl8_31) (LevelN_append stopl8_32 (LevelN_append stopl8_33 stopl8_34)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_35 stopl8_36) (LevelN_append stopl8_37 stopl8_38)) (LevelN_append (LevelN_append stopl8_39 stopl8_40) (LevelN_append stopl8_41 (LevelN_append stopl8_42 stopl8_43)))) (LevelN_append (LevelN_append (LevelN_append stopl8_44 stopl8_45) (LevelN_append stopl8_46 stopl8_47)) (LevelN_append (LevelN_append stopl8_48 stopl8_49) (LevelN_append stopl8_50 (LevelN_append stopl8_51 stopl8_52))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_53 stopl8_54) (LevelN_append stopl8_55 stopl8_56)) (LevelN_append (LevelN_append stopl8_57 stopl8_58) (LevelN_append stopl8_59 (LevelN_append stopl8_60 stopl8_61)))) (LevelN_append (LevelN_append (LevelN_append stopl8_62 stopl8_63) (LevelN_append stopl8_64 stopl8_65)) (LevelN_append (LevelN_append stopl8_66 stopl8_67) (LevelN_append stopl8_68 (LevelN_append stopl8_69 stopl8_70)))))))
def stop_x_8:=toC16 stop_d_8
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_8:2811=stop_d_8.length:=by decide+kernel
abbrev stopL9:=LevelN true stop_T 9
theorem stopg9 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 8 466 466 2811 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_8 Wp hs=true):stopL9 Wp:=levelStep_fast (nl:=2811) (nx:=stop_x_8) hs stop_cfg stop_l_8 stop_n_8 rfl h
def stopd9_0:=stops 40 [0x4078bb4050bb40f8bd,0x2217e81217e802a4bf,0x417a80717e80017e8,0x5fa01472ed009a9768,0xa00892fc4ec7f4070a,0x18d1fd00c697e1123f,0x3fcc1fd04c2fe6d47f,0x7f0a51fd005297e4f2,0x2fd01c2ec1202ec6ac,0xf842a02fd0582fc620,0xfa09c5fa0585f9a405,0x7d36e5fa0145fba405,0x2da3fbe16d2fc4147f,0x2f91fdf17c97e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_0:stopL9 stopd9_0:=stopg9 (stoph 688 466 [0xc93b51a7136163c43f,0xdc6df36cad8964a127,0xb6259494a12515469d,0xe84c9fc69ddc59fcb2,0xd78ab545456844ecac,0xf2f476e4db454f4a92,0x3d71effd7eec839a38,0xa9a0247898a3ec318d,0xee3ae3b5a2c5d5d530,0x6a78e84ad7b47c2d4e,0x5d932298af1314797e,0xa777143d63b3347627,0x4c47a2ffa3125df7b1,0xe13ee0fd96f51bfd75,0xf2e094f2ee258f37e5,0x6318c782d18c62438e,0xbe6da2ca264515e68c,0x6567399984cda8d38d,0xc29fa0e8d3bb8abcb9,0x12be7de6d0713b12ae,0xb98dd929fb23e8f64b,0x438b72aee7cac63155,0x4d5269f2b52553f892,0xe275f72ec7f3c9fc63,0xd97469c56e4bfa2751,0x3b3c0b93716d136eb5,0x3c4b937aef426c797a,0x6f2a68abf7bd091ec7,0xee22d32368c7dfcab4,0x6b8c69e3bbabdd9ef3,0xf3ba99f3c6898a3c8f,0xee2c17e911e3bca796,0x8c4f32f7bddaf6d74e,0xf578efbc4022153c08,0x8c557813ccb5f7bad7,0xbce9ed44b406b98a2e,0xf371cbcd18dad03a68,0xcef79e6f7559ed5f3e,0x2591eab9a9e3dffaeb,0xc4f17b1f97dcedf5ce,0x9ddc75c73fcbba476b,0xf26f6f32bc835eedae,0x25d13e8a65cc96fcca,0x7bd5b00a31bfdee42a,0xb4eee2a42c7d7b72ab,0x911c99f245ba85d35,0x1c507a972b1d1c5c22,0x3150d848716e3fca7a,0x5d980a18510a68beca,0xfac72bc38c04452259,0x478b71ce4bcbfa2351,0xbd1226279378fbfac2,0x37c781f549e62e1274,0x8956c52c7e1cf69bb9,0x6e3cd4ca713a6eb6ed,0xf12c9f99a3dde56fda,0x32c765631bb620e068,0xec7cad9e5e3bee0950,0x57ae8dae639ccd672d,0xd77ac8253ad551ab7e,0x46128fcc95a9a0a5d4,0xcdf5ef9c69227144ba,0xafd67b1f2b77cefe8f,0xeff8fd9db1c2e624b3,0x49a5fc1bba6dac70b1,0xee8808e44bf52f00c7,0x3774db1df651892dcd,0x47e6c237d008e488a8,0x72a516ca444632345,0x9b2094bc8946fa011c,0x2ecddc389eef9f9d1f,0xe3f57cdb9ff4fe9116,0x8718ebb49d2227dd4b,0xf8b3e9155e92c9fd04,0x4ab03b455e63187253,0xf49fb4889bd24eda42,0xfe313b8c69aa4d3e57,0xb526635eb6bc62c3a4,0xa923b1b8aad302e75d,0x399a1239]) (by decide+kernel)
def stopd9_1:=stops 40 [0x3fb61fdf362fe6e47f,0x7f1531fdf0a997e83e,0x2fdf1e2eca3e2ecaa4,0xfc47c5fbe485f854be,0xd967c5ebe1c5f807c5,0xf8c7c5fbe385d827c5,0x34f8bf0857c5fbeb05,0x74f8bf7d38bf7cb0bf,0x54942ec24c7b7c28bf,0x2165d94485d84285d8,0x176502bcbb8850bb28,0x17650717728a17600a,0x17653217658a176513,0xb8a176533]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_1:stopL9 stopd9_1:=stopg9 (stoph 702 727 [0xb3be8edbdfd47155b9,0x41d996350b44b03b43,0x8c558e9454b5edefbc,0x56bd1744b502b98a1e,0x36bdada1d46321268c,0xf26da31b5a8c4d18e1,0xf0f0023b6d7fbeeca,0x7bb7baf883b32c692c,0xb377cc4eaf38f9b3b5,0xb68fbb236a5b1f6e64,0x9c5ce477af6e556f7a,0xdf371795932ba607b4,0x1fbc7195d4c6ac293a,0x151ccfe64f2b626675,0xb893b4fe9751fbc6de,0x3c49dd4e553fbfc4ea,0x91d4f726c9aa5311e5,0x94ed7b0b8cd8a6051b,0x44a75a2c4e9fce87fb,0x780c630e7710a0e17,0x7bdfef1b4583412599,0xe771520d5734875ed,0xed713e3fcc96641f03,0x45e388676d616fccd1,0x3e839cf7b8c9543f6,0xc5ec48190b12c578cf,0x9de7959e92baabd518,0x55cd39cf40ea7d61ac,0xa0f85a7a4aeaaf525e,0xc4aba561a6a2d462c1,0xba2f58eb2569efdcaa,0xf049f2c49572fe73cf,0x9e2f2bfb989e49e3a0,0x8ed52798b071d3898,0x1313dac4aa4dee3f10,0x712d279520937d93b4,0x6892ac71b086c247bc,0xcfe54885f7472a6913,0x9049f5aac4814c5b99,0x4af3cf5ae6b004d8f5,0xb7a4b307e7dd7eb889,0xcf32ba2c0533b6dc5c,0x77282d4df332ec6d79,0xe999c0e3fb687d6dd4,0x1c66fd125b9f5900db,0x472e44a16c6773b201,0x912281c9f99dd2f680,0x4e676f99b917240220,0x44e39e740e5ed008e4,0xe75c8a77519ac687ae,0xdfaf92be5432123d8c,0x53469f87cbd29a57be,0x8ca9f5730268c631b0,0xc490eb6d2b6a5a24b5,0x23da31b5531b8c6cc4,0xfd3e6ca74c4abb5d3,0x3764c389075b895c63,0xa34fdd2a32d28c71c6,0x8ab62596772acddda9,0xbf51b36af79a6b7b63,0x45b760eb174af18ab6,0xdcd18ab629d3449c61,0xe39d75dc9b1246e314,0x18c7c24398b726e4fc,0x626af668b284d18c63,0x670b3856f9b657490e,0x8af5ce31273948390f,0x44c668dc1e6a55e3c9,0x6e4fcaef7ae767cb23,0xbc9d2b8e8ca384d18a,0x189d8fb4959b2d1d31,0x594ac9d91a571a776e,0xb2b90a1ec67b2258ae,0x24abad94631a7cdc69,0x89a577576a34fe6c9a,0x5bd9763e5a34fb126d,0xfb2e59a2379f257cf5,0x4d3518b1e57b3d493d,0x9b7cdb15e56016d0d4,0]) (by decide+kernel)
def stopd9_2:=stops 40 [0x2960bb1850bb2820bb,0x1617668a17610a50bb,0x5176e8a1765271765,0xcf242ec21e2edc0f65,0x3c5d8579e2ee21e2e,0x63c5d9e1c5dca3c5d8,0xe3c5de63c5d963c5da,0xa3c5d9eb05d883c5da,0xe145dba3c5d9e9c5d9,0x7f27b1fc89c7f483f9,0x1525f840a92dce1c,0x62fc2a4717f282a4bf,0x15220bf5c1525f854a,0x11216e11217e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_2:stopL9 stopd9_2:=stopg9 (stoph 660 987 [0x5b207485124f14d9ca,0x1ad35364e8dc4df345,0xbbdab892054168885a,0x6318d85272de85d942,0xd4f9b221312af225cc,0x8a5cd3e6e32125a995,0xe6269fb892ba0d3338,0x56da32b0b39ea65f4c,0x3b9dbf971188965a9a,0x9876053733e20512d3,0x2ba7cd8074a4c41a7d,0xd7153fb3a68c496bc9,0x1f73a7d5389450f7c2,0x3d1248c5a8a627ceba,0x5a9a574d3e6f5f5217,0x8321a7caf55ea55ca1,0x48aa4ee5112a351be4,0x2dcce7a1f55e624844,0xe6df56d124dedca9f6,0x12ca93cd44eb1659c2,0x4679ef47eb3db8a225,0xabded7bf93c944cb55,0x7c7268c631d7546318,0xc7904dcb4487132895,0x7d9fcaae98956c8f68,0x718dd927b95f1aa318,0xccf4bc6fdfcf46a31c,0xf28fa95cb23b636892,0x35d9a4718ab6279f5c,0x2eaa49a24f52a2bfbc,0x7496f6572cad907346,0xc703a1627c7b8ff2ee,0x9544c5ef2d7ae9a318,0xbbf5dfa67f2cad1c84,0xc995051893e5a2dc5f,0xbe044f36b965cccff4,0x139c77b9b4bba5f78a,0x4ada6f15889f4d33ed,0x1a7768165deb26e7d0,0x2259495d729fcafc25,0x9b33f98ab6097ec6ca,0x2ec6d167b126f968c6,0x3178cb9f8123eed23a,0x685143dcca81c4dbef,0x4f3ab96b0ab00b77a9,0x4a24b089af77b2bd74,0x37ceb9621cd11740f8,0xde59df4287d2f89a59,0xf7d9b67f2d18c84bf1,0x5d9f95fb69028ec3b1,0x67ab39d638965fccfc,0x2be402cad8d7128147,0x8c67f24139d126e7,0xb859f33d1ebef512b,0x761e5ad538b665c9b2,0x3da02c7392f33e626a,0x70e36cf56d1279fe53,0xfe2b3d9b970550ad61,0x8ff3ac241ca7b1f6fd,0xa6a92ad3f57fc48ec3,0x13f8c55255fe48ee31,0x55a297a569fbae807f,0x7898c556569aa68d36,0x52aae4312bcada02c4,0x676c2cac95589dad4f,0x8a493e2dc5f8df5b01,0x5d6e1071249cc341b0,0x7d4a6171f8c9d4442c,0xbcc03f9174f75059f5,0xf5a95b534123c49ae3,0x9e5407f13fa4f73aca,0xc452e6fbd88bb134b1,0x1dea7f0ece2f4b0b25,0x3b01fcb2d13696e174,0x6ce4e03f94ece2ea72,0x55ab18aacac0981954,0x118ed29898c]) (by decide+kernel)
def stopd9_3:=stops 40 [0x800be0800bf0910bf,0x2c10bf0898be0838bf,0xd7042fc2662fc7447f,0x17e5d840a12ec2082f,0x30b70870bb0808bb08,0x10b73410bf0960b708,0xd0bf0938bf08b0b734,0xbda0ded07f08d0af08,0xe10817f3763f8414b2,0xd63f9017c80fe10813,0xd10fe11113e11117e4,0x17ee8217e30a3fa217,0xe71fc39d217e105]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_3:stopL9 stopd9_3:=stopg9 (stoph 1102 1208 [0x1826102608ab2b0220,0x62826208f936049026,0x9920990098e098c2a2,0xc04cb29e380d209940,0x4cf04ce09544cd04c,0x9a409a223c4c104d0,0x12f0609429d55100d2,0xa00d279484ca05130c,0x9a809a600d2010a00e,0x531358bb135487d6f0,0xb609b409b209b009ae,0x4de04dd04dc2d5789,0x6904e204e104e004df,0x39813941390138c740,0x4ea04e904e804e7151,0xed04ec00690913ac14,0xd279484ef04ee04,0xe6089e609e409e209e,0x9ec09ea09e809782c,0xf609f409f209f009ee,0x7f827f027e8489f809,0x28182810280828002,0x838283026502828282,0x8a6a8a1263ebe28402,0x2050c050b0912ec142,0x3b14e6c84ca050d04c,0x2be143c14384604880,0x289828910f8a220a20,0xa2e0a2c3be28a828a0,0xa563a850615478a300,0x28d90faae14681464d,0x28f828f028e828e0,0xfc4ec0522052111e29,0xeac09b11f1490148c0,0x9382930a8a4a27e487,0x9fabc9ba6294829402,0x40128291829582950,0x97829704c52d052c38,0xb93cebe29880e29802,0xd812409da0a660a646,0x829b029a8a8a6823e4,0x9d029c8277029c029b,0x290a726429d829d82,0x3fd7c53d053c0d0278,0x4150014fc14f82725,0x1f815084727ee1f15,0x1c151815141510150c,0x14cc0715207b14ac15,0x1524870094d7cd14ec,0xc052a09f55152c1528,0xf054e01c532054d054,0x1fd3a852404ef05c54,0x25c0284bff43429d8,0x5221c94fc55105500d,0x55605550554055305,0x815641560b40530557,0x9e02b157007156c156,0xc43e481300aba01100,0x20d8ac20ac00abe0ab,0x815941590158cb7c56,0x62b488f15a0159c159,0x15ac13c415a802205,0xade0adc33c56d3915b,0x80ae60ae40ae20ae00,0x9825e8a8aea01100ae,0xc5ae28c82870279026,0x5760550053c052c27,0x7a0579057804bd0577,0x57e057d057c057b05,0x83058205810580057f,0xc38ac5860585058405,0xa25f004402c482c402,0xb8a340a1e09e609a82,0xf8154414f414b49ed6,0x16341630162c162812,0x4816441640163c1638,0x165816541650164c16,0xa8a89880b2e2b54d13,0x29f028d8288027a026,0xc82cc02bc02af02a90,0x2ce82ce02cd82cd02c,0x1f167c00ab54022cf0,0x44413d413582812a48,0xc154c14fc009414701,0x2d082d01cf15ac157,0xa09ec2a2d202d182d1,0xa705a61556050048b4,0xf122d502d48cc5a805,0x4d704c51527d2a297,0xac05ab051d051204f7,0x80a5c4f485ad04bb05,0xad80ac00aa80a800a6,0xb5c2b162815e4f0d0,0x660b640b620b600b5e,0x9980b6c0b6a0b680b,0x720b6c09760b700b6e,0x8b3e0b780b760b740b,0x2df99a2562df02de8a,0xf804d904d815042e00,0xe4f2851e0514051304,0xb820ac20aaa0a820a5,0xc0b8a0b880b860b840,0xb800b920b900b8e0b8,0xb02b013e4545ca18f0,0xd02e684e2e6168b962,0x4568f81106be049027,0x2c47c57a3d55c9b015,0xb5c0b400b34005516,0xe2e882e8048b9e0b9c,0x9f62a2ea02e982e908,0x4122eb02ea9eaac610,0xbae5d8b34638ada0ac,0xb02a2e082d794c9508,0xbb80bb60bb40bb20b,0x5de11c4da15e4d8bba,0x57b15fbc55611d524,0x53d1b1780177c5458c,0x5051504db142a93cb9,0x5e20557054205e1052,0x505cb05a605e405e30,0x84fc05e709545e605e,0x16c015b8158ccf1642,0xab17ac17a817a417a0,0x817b417b0179c57dfc,0xd050604fd1d17bc17b,0x782b21afeae84fe04f,0x3017c0a62c682be02b,0xd082cd84a055170813,0x82e182e102d902d882,0x11e2e702f982f902f8,0x145da05d005f505f4,0x7e017dc17d817c417a,0xeae84fe1d17e817e41,0x2c702be82b802b29af,0xb381261170c17eca6,0x478bfa0bf80bec0b44,0xc5e905176c174417f8,0x5857da812753aa72d7,0x4581370b451318f714,0x17fc1498d7dd145c1,0x4054305350514a8180,0x4163c15f8d7c558054,0x71016e0180816a8180,0x880b660b500b4e31e1,0x8123019c8b980b8a0b,0x754d5af8c0c0c0a0c0,0x44c7051704dc0c24e2,0xc14d81820181c149c1,0x71418281824164015f,0x13fc18341830182c1,0x70f6af9f79b1644160,0xbf80be42a307830,0x812c0c220c200a0c0a,0x8489760c242a2e308f,0x80030a02e7830982f8,0x15c41598a73d428082,0x2ce841025816481604,0x605b505b429c3e2d18,0x105ea05dc11c5c705c,0x20c2c23c61505f605f,0x8e43e8f812c0c2e0a0,0x8c340c320bec0c300b,0xce012c67a99f186c47,0x78108b260b040ae40a,0x4f177417481690bb16,0x26e8a8c3813ee2f59,0x61f061e061d15e281,0x2c07e31082958cc620,0x9d3f95fc2e504ecf81,0x8c834936b1f5317325,0xc02818281026f026e8,0x2ac82a28294028f828,0x3e04b02ca02c182ad0,0x88ca78c440b9a0b523,0x4140c1378189014601,0x25818a0189c1898189,0x53c62b062a062919f0,0x904c80424d252d0c58,0xdeac59505840537052,0x190613062e395462d3,0x18e2cb02c29a6247c6,0x4a918bc47da2e402db,0x63004c104bf1526529,0x4e6b5c520050404df0,0x240ab60a640c620a60,0x47f5fe45730d8ad001,0xdc83198319025f88d5,0x31a0f64b347f22e702,0xfc02fb8a8ba67231a8,0xc6c0c440c2a0c085a2,0x20c700c6e09840c6c0,0xc7a0c780c760c740c7,0x2cf9cf551ffdd0a660,0x63f0918f847f22e78,0x754636064206410640,0xc904c009840118a4a0,0xe4b5c521050504e004,0x481240ab80a700a624,0x30afeeb915d0362b49,0x2fc82ea02dd026002c,0x30b04e303030282fd0,0x24fc636062f11e3118,0xd57d927e32203218fa,0xa21918191425d290b1,0x6ec9e791432403238f,0xc064b064a06493ed5e,0x9e0c9c638c9a722864,0xca00c]) (by decide+kernel)
def stopd9_4:=stops 40 [0x42052fc20fe905b4bf,0x271fc49d217e40a3fa,0x485f8468fe90234bf1,0xe1fd26e2fc2d47f0b5,0xa42dc3ac7f0eb485fe,0xbf0af485fc4485f885,0xbf9490bf0090be0090,0xbf4c90be4c90bf4838,0xbf5c90bfcc90bf2c90,0xbf3890bb0490bb1090,0xbf7490bf9c90bf3490,0x47f1551f45547f4828,0x17e0042cbf4231fcac,0x2e10b2fc42c7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_4:stopL9 stopd9_4:=stopg9 (stoph 690 1617 [0xac08814c4ab27fc6a6,0xb5bb0739e7fdaf8924,0xfa37125b955b966d32,0x3146dcaad0226c8ecc,0x5892c8ecab4ab9364e,0x9968db1d08ad176d45,0x18a99d03e0ea533a09,0x57fa799306d61792dd,0xc2dea26d103e08c64e,0xb02607b12b17b93707,0x317014aeb0844e9dda,0x8db45c73131092cac6,0xd00257df13156dcfbd,0xc8dedd2514fe301223,0x87ede7268bf09a312b,0x7a3fcce9e66a667cd,0x1c6314767714e6b245,0xbe121cd3ad8591367d,0x4ab3dacb113a718412,0x5620a19c9b6b1d18da,0x8d40e5796b63764fae,0x4e63d0fab3b560b518,0xcf2b026077c6d55649,0x2e56b46204c0ad58c6,0xfad71e25d8b51de55a,0xe75d6d3afc2dee020c,0x3cc518a9306578ef39,0xddf0556a9cd4f1c083,0x668eba540f400478cc,0x1489a5552c9dd19010,0xd8ee2c16708ba18014,0x3c755734e655abf469,0x85092020ce5c40a02,0x5d2facf69e178737ca,0xd18a4e4bcab9a746e9,0x18c6318f560742d1bb,0x484ac098247463a2a5,0x68ff0727ac9cab498a,0x4189fb7aaa3192949,0x4b3dddafe55a87343e,0xf6723008ca42cc0984,0x4d6cb674ef9e75fe87,0x60571d28d3e33b64fc,0x27135cada94ae99502,0x5d156327b2744c28f9,0x29d4620979197129e5,0xc6f5f9647cc4ea253f,0xfb25e8804a010623fb,0x6777fefb4648046529,0xc4d9ab7e510b1c2ad4,0x593f8feca31e0a9e6f,0x8a7be160094020c880,0xbd460a4fc5cb951885,0xb291339588917bffec,0xb0b0bb4374f106adf,0xc657a1c025008313f8,0x6ea0094e3927e0f491,0x98e00943dce785922f,0xbe5aeab0bc7136829f,0x54a2bd49c809802cd0,0x97b777ae21d12c89f4,0xe850f2ce79d2fa4f4d,0xb27a0b382fd6bab630,0x41366edfc442bb25d2,0xc903c145cb79ef4ce9,0x51343acbd9b8864aa9,0x2a884c42279c70aa1,0xc55a6cbd690c95a192,0xd594552167860ad77b,0xddacf2d4ded99ddf34,0xff365e56535732e5d3,0x3e04194e8f9a9c69b9,0xa318ebe8b31e402caa,0x80682d7b0aa06e0bb9,0x152959815d80465216,0x4bee1d302bcd748baf,0x849f01b815ec6b7997,0xda3157a74ada31555d,0xb2aafdd5e01657ab4a,0xd57ae4afdc957db190,0x5a8953006d5595d85a,0x8a03a80428eebec31,0x67da654c2c5d249ed6,0x53c07600913df824ea,0x312e029002780fca7]) (by decide+kernel)
def stopd9_5:=stops 40 [0x42fcd08596e21620bf,0xee20e79761be3f86fc,0x63c7f18f885fc41e32,0x6217e20e3fc40af2bc,0xc52fc43c7f17d1fc5f,0x217e02217e38a3fc41,0x217f11317f10717f2a,0x215f10417eba217e5a,0x515f12717e6a217e32,0x7657615e5dad78ff10,0x8fe38615e5f95e8579,0xf84e85797f37a3f8e1,0x13a2f84e8fe13a15e4,0x793e18615e5fcdf8fe,0x1863f86185]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_5:stopL9 stopd9_5:=stopg9 (stoph 587 1847 [0x5c3f31d117a4a77b1,0xb93936f059c0a10097,0xbb4d6123c5b97b4ab0,0x36d12792094a9a02af,0xefd1bd70b4401b0476,0xab6e7df101b08e26b9,0x2857cb44dc63101c88,0xa7d813509f5bffe202,0xf7f3ca364760250c71,0x368bfe5f99fa720250,0xe50321e51b23b01146,0x9084ae58bd84af26d5,0x32aadbdec6f9895e25,0x677f9e62ac62bd25f5,0x63003d800c61beac49,0xb6a3abcbd554a14d8,0xf927c6395f6a380c63,0x73b5f3ae60301c9b37,0xc0601927352480c034,0xf901806f0ab6e7dec6,0xb401c001805583f8ab,0x62642ad1139b0c6407,0x43c9b81cdf37c80c04,0xff7b2b6e4dade624df,0x8d83f3137ccf35daa8,0xb8d5d91dadbbd3d7f6,0xc41e4793ce055ec6fd,0x10a29e7407517705a,0x25b8bf23d5e4a5693f,0x18dbc2ee0389241b70,0x609584f2caf559185,0xa3abcdc5642d65070c,0xcdf021001e08abe9f1,0xd8455fcbbe4f26f1a3,0xf012200ec13339980,0xe6f9be40601dfb7e85,0xc6b797eb4086007315,0x518c726e693dcab026,0x29001b0d78aac8c05,0x298d1b792d2bb90278,0x6f60bb816d37a3cfa0,0x3bdc1dafcb00a65863,0x79ff028495c8e03617,0x692a3a85c0ece04b91,0x870580d803dc26e63d,0xa62347e080a66da83,0x26c9aadda0328e5588,0xa9ccd8428e5b95b791,0xb79db40ee6172b0280,0x85cdcabcb12ec6d6fa,0x560561f75f9527c9b2,0x4e0334adca929fb957,0xf254d863403e002462,0x24612e2fc8e6b8f756,0x180dc455637cb23508,0xd95f28e3156defe7ef,0x838822aa06428e31a7,0x8abc9b890e646caf06,0x3e464abe0737bf9571,0xd87824fb957b5aee09,0x107127346af00daea7,0xf2af10c5dfb7c882e3,0xb70634fe4dc4ef4634,0x2f234a9fcb2e438a0d,0xe34f77e34f6372177f,0xc8f9df7b25df6f7f2a,0xe3bc8bb977c8f11e3d,0xc87161b27dd5eae29b,0x6d4f5b157a3e95f9b5,0x936d6b2bc962dcc2f2,0x1117]) (by decide+kernel)
def stopd9_6:=stops 40 [0xf1c5f800af2fc30c5f,0xfd705797e582bcbf0a,0xf38bf3415e5f857882,0x70fe00717c00717e15,0xf806c5fa81fd4002fc,0xc00b70c00bf005f65,0x5f8008d2fc30ee187f,0x1cbf643b80645b8064,0x262fe80fe02817e004,0xca005fa61fc02627c0,0x96005fca005f4a004f,0xae005f80cc5f80c85f,0x80385d82005d80105f,0xc005f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_6:stopL9 stopd9_6:=stopg9 (stoph 1285 2003 [0xd0bcdae438c0d92caf,0x1f781f741f701f6c47,0xa010a3be3f00af1f7c,0x7a390e23caf74df00e,0xa8fc60fc40fc25357b,0x7e40957c3e8f2255e,0xfd5f120177c0760091,0x8fca2ae24d701362b0,0x1f981f7c1f5860f871,0xc53c3eb9c102900278,0x3bd1fa81fa41fa01f9,0x284025c240533eedea,0xb05b81d080a60b98e0,0x2420500ad1a38fcc0f,0xa70fd80fd616e247d9,0xe07ed07da2020560ac,0x7f1030607f007ef07e,0x297393a43f90e87ebc,0x968fea0fe8123f9803,0x41fe01fdc1fd8e6177,0x24be3fd83fd0b0a1fe,0xe38e61c681863603e,0x1c584a269e65734b1f,0xfe0ffc0ffa5a3fe08d,0xca1004100210000f,0x5f2014201057fb9006,0x100ff8272880708062,0x810161014536901210,0x1e101c101a0ffa101,0x600ca1024102210201,0x8502050f7579026100,0x25dfd2941299f01d80,0x10063bfa32024401d8,0xd0a780ec7b901a1026,0x5c45baf1fd420241f,0x2e102c102a00f80152,0x103610341032103010,0x9f903e103c103a1038,0x6b0c70d79241084101,0xb98403e01c79a860c,0x467f3f90e48dabc966,0xe00549690120fe8104,0x4c104a10483a411803,0x5e41499f9050104e10,0x20b020ac20a801f027,0x830082f082e082d33f,0xefe85b46bc83208310,0x5eb97403e01c800549,0x81fd4d7e7f3b91a44e,0xf5520d001f020cc0b8,0xf920e020dc20d820d4,0x107200f8015213afcf,0x41e841e19f90761074,0x104208420041f841f0,0x3ddd7908810865a42,0x48009a084708460845,0x1506bc2e23d0bbc248,0x810961094109201700,0x5e0f904909a0134109,0x9c21aaf15cb20e440f,0x144b652140213cc790,0x10a610a4698ad02682,0x9f344290aa3a490a8,0x60392052158761c815,0x818081607f8080a07f,0xe2c888561d0f2124b4,0x90b44a290b210b010a,0xe0b085972e5507261d,0xa28521690c48cabbd5,0x885b13a566abc11398,0xc80a07f6085c26f272,0x10be104810bc10ba3b,0x1843115f8790c210c0,0x33043296e4320eda43,0x3512e4348434043384,0x21b4bdd10d810d60a4,0x2e3bc7f9080b07f725,0xae57e1e42516903210,0x96e4370a90b010aa10,0x1de439043884380437,0xa2afc39403c31d01f4,0xea10e85deb0844399c,0x10ec0fc25bcce28510,0x9690160fee10f010ee,0x7b2dc87a08791de438,0x87e087d2bfb487c08,0x867088108802dc87f,0x268395088208690868,0x2ce514096d583acb57,0x83bc7f808830597da5,0x10e110c106a110a110,0x844515f87911211101,0x1a5b91182c8b4c4445,0x42240223c871111c11,0xe027293a4b92248224,0xa3bc89408930955ba4,0x9255f872c07863c03e,0xcae281112c60e88953,0xff21130112e0fc45b,0x3811361134113210e4,0x1140113e113c113a11,0x88f21c4e4a7451142,0xd748a408a308a20890,0xc0f248a708a608a52,0x58526488a805225c22,0x8eac880f801ffb2068,0xe45072e1d91540a454,0x1d22b022ac65685772,0x43d23aacd44c528883,0x3a80429af22b822b4,0xe840d90e4f690da0a,0x15210b010ae3a42584,0x524615dab0641cc029,0x3b2e4e2abe45784e8,0xb444b842c042b96916,0x8b208b12ed5832761,0x22d822d457c8b408b3,0x301fe8b48b00522dc,0xc2130207820701fec2,0x22e822e4148b81d024,0x31f01f615f22f022ec,0x7e30593dc82743990,0xc07fa08bf08be08bd,0x3042300155f22ecb48,0xd52310230c748c22d2,0xaa07342b0c8007dc57,0x118c11780ff6118a10,0x194119211905a2918e,0x919a1198119607ba49,0x22b80c6103e23d2e57,0x6b0f957917010dc10b,0xae9581ae3d073600c6,0xe0319aed2338651a12,0xe5b024057dce145b55,0x584680e81da1052119,0x20842080024057da43,0xe010b410de4b6f2134,0x15fc91741172115410,0x24007e0648d208d1,0x8e4215d0b025c720e7,0x2350b791a211a623c,0xaf03b44646a8af024,0x1246b8afe55f68a46b,0x619080fc80480a91b0,0x846908eaf45d602853,0xdb08da11d5e048046c,0x750085080815e8c8,0xa5a46f046e8af748dc,0x8bc087229822e63901,0x1dc7fd1154491a423c,0x7094eec11708e008df,0x4c11731ed1ff4755e4,0xa2248d111e45d84389,0x431764718471008b88,0xa95f4fb955a6403980,0x69dd810c00e6101a68,0x2f4226021d8a7ccdfb,0xa0e742394239023142,0x8e708e607fc1165c6,0xec0851d01d4271c124,0x8f23a46647404bb4e,0x80ff810060a4758475,0x8ce08be087729e3824,0x2047684760491a623c,0x40a4bb764778477009,0x117e10f010b8536904,0xe811e611e411e211e0,0x11f011ee11ec11ea11,0xff81ff0204c23e4b51,0x617804271aff720381,0x210217487d41f026cd,0xd4209023e8b5522bc2,0x476b23f023ec0b1420,0x7c32235e46c846a18f,0x1fa20eae75c620e780,0x40703ff047a0165849,0x2480047f9a8791fc3a,0x208439206120412021,0x10120e120c5a482829,0x2163a48518f5921212,0x1e121c124869692181,0xf27b491105d7922012,0x1cf8762910a10bc3ba,0x7244ce6d2448775e4e,0x50242d635ed20a447d,0x4920a122a3a1fac524,0x190918091709162dd6,0xec21805747b7ebd1c9,0xa4600b02226c221c21,0x5a470e80279235457a,0xe48d1aabd0658ee65c,0x4e0444043e04309cf5,0xa1092318230457d5a4,0xc6bd05489ab9571483,0x1d0f2470246c476860,0xf1091f0907091e091d,0x9693af24918092000,0x124407ba4220421849,0xbfe4199efb92460184,0x1046382e44e844497f,0x8877d783f41246d006,0x504572217c4a01dc0e,0x2509241df1e47f1afb,0xf07ff00c209262d949,0xc20e420a8efc076080,0xd08620501d40bc4213,0x2bc88ab089e088a087,0xdf08db08d615ea9184,0x32301fe3bf37c8e208,0x4ae158021492700750,0x7a847704730af40d22,0x8471046f840783ff84,0x9484940492048d847f,0xe49600428495849504,0x82b07f77c810080015,0x218c742f20850083a0,0xea22b0227c222c21f8,0xf238c238057aa4618a,0x15fe9d0c9007fc1fcd,0x608ef08e7102488ab8,0x8e308e00810080008f,0xe092d0925091c09000,0x1d0bcc6483b082c092,0x219024c4b4930092f,0x661264121d184c5223,0x4278fd6fabf9126812,0xdc24d824a0765c924d,0x9382d24]) (by decide+kernel)
def stopd9_7:=stops 40 [0x4013e10a00bf0160bf,0xc27c02c2fcd002fc21,0xa2fdd002fc04e2fc02,0x62fa50e27e50e2fc00,0x62fe5642fe5162fe52,0x11fe5082fd74a2fe56,0x94bb9470bb9408bb23,0xfe50c2fe512b977288,0x9a945fca0852fe5582,0x4b865fca9c5fca585f,0x745f8b98ff285ccbf9,0x47f946125fca145fca,0x81c5e981c5f801fcc2,0x607d303f9]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_7:stopL9 stopd9_7:=stopg9 (stoph 726 2155 [0xba1e48284c26985e6d,0xa0cafe7ddf6f649c96,0x3a405223460a3d217,0xabbad165dd972a844b,0x4121d284471f229613,0x12765aed5c638cf127,0x6d7bccfdaed5c2923a,0x7121d302a86525c7a7,0xad1207985ea5ab79e,0xf049e849e12ecd522c,0x16eab94422601d3849,0x4b6c44f929374ccadd,0x70997244824047453a,0x743c92d0929093f090,0x209411d24e4250016d,0x9441a74daa250c2494,0x68280ea010a6bc9450,0xd0bd8b5673be876643,0xe6b9341d402911e185,0x2d24782408b3da799e,0x85251c249461d74926,0x4135ceba1d9fb3da7,0x22b490339241d48448,0x48453045284a404abf,0xc4e4a50290da07ba4a,0xda35489129008cfb57,0xf6cc2dc9089a07541,0xa75d575a2ba4970495,0xd6cf24abd5228c224c,0x675c6211380eac03f4,0x211901296136cbb2eb,0x4a6007e8f7a91d2119,0x6fb22929a2bc3dd46,0x60253cb6af24f444a7,0x4939095009dd039c24,0xf30bdc53ce7808205b,0x4452044a044112d38f,0x1937c8e139548c41f4,0x16844f03ac00820200,0x8ea19abcde4cb2d997,0x78104121463fcc8e10,0x524ac5781ce2324685,0x3b17bb7f12a263eb4,0x254cf72548dfc0488,0x582554571f53d9f255,0xf92b011e85ee255c25,0xb0925685604d84ac81,0x2ac112095c0957dc95,0x25780fc95d3937ae4f,0xfdf3f7243f02780290,0x2be230848664ac16fb,0x812e3fe05097f92c01,0xc812c612c412c20bbd,0x70fc95b15e4dfbeb92,0x594058c3b25782564f,0x12d00392ce1325982,0x1ea11dc11cc12d200f,0xaf84aa86f92aa12a61,0xb5004204b2813c1ae4,0xbad2a03004b604b584,0x10254c01d825b825b4,0x25c425c001e025bc02,0x58255023d823bc239c,0x27935c96009560df25,0xe03004b916d2549660,0x12e600f011ee12a83b,0xd8b7cd92ea12e80108,0x23e001e025d8021001,0xb6004880809c92ee2b,0x5279018025e0279364,0xf25e4560871c9bc74d,0x9124bd8ac0a0097a19,0x1e0021025f425f0f8,0xf0ac10431c3ff1a255,0x97415815812fe33e4b,0x5d4255c559f265d4ac,0xc95b09800954925dc2,0x75c1dfc4be34af26,0x212ae11f211d05d88a,0x2fc12f612e412da12c,0x259cd72588b48e9399,0x9306130413023bfc9b,0x630df23a8e60e0301c,0xc0726c96e096835c9,0x9b0180e4d810800f00,0x40926106647580301c,0x39ec060098515fbc96,0x11063a03a9aff7b1da,0x96ef915b59ab05112e,0x6ca9d021401d4255ea,0x7d8ed1d8f95fefaf81,0xefdcafb486d0501d4d,0x8627f6fc3013dfe767,0x98a09890988098709,0xc940804f72498b0059,0x8a2075e730bbc26300,0x98e098d33f7ee6510,0x9920dc9910990098f,0x590996099509940993,0xe4fedffbfbecddf780,0x336133413321330132,0xa12a212a4133800b21,0x407607b933c0402133,0x2a466efbcc9ad9108a,0x6134413421340133e1,0x34c134a1348131e134,0x5fe85f604047b934e1,0x4f86845327f0ec46ff,0x13dfe700b21ba9924,0x5909a909a81bf9fc3,0x549ac021309ab09aa0,0x49b009af09ae09ad3d,0x9b127f6ffdc90164e,0xb509b4005909b309b2,0x9b909b809b709b609,0xfdc9bc020209bb09ba,0x8d784845427f0ec86f,0x21d00b21b89364c8ad,0x9be09bd2bf12a27be,0xc309c209c109c009bf,0x9c50213028109c409,0xca09c909c809c709c6,0x9ce09cd09cc09cb09]) (by decide+kernel)
def stopd9_8:=stops 40 [0xf2fc46c717a3854cbf,0xfc29c7f0a71c5f8e26,0xc21e5f8d48e2fc76e2,0x943f8728fe1ca38bf1,0x4c38be4c389f4c38bf,0xcc38bfc838bf2c38bf,0x438bb1038bf5c38bf,0xb038bf1838bf3838bb,0xe2fc214713e10a38bf,0xe2fd60e27d60e2fcd0,0xb1fc50e2fdd0e2fe70,0xfc7a5317640e98bb1e,0xbd317e1c23f870a62,0x4c57f04c5f93aa62bd,0x70]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_8:stopL9 stopd9_8:=stopg9 (stoph 692 2511 [0xf5cc30103061bc5ef1,0x4810a0de2f7d7b949d,0x76612c0a38d18bfe0c,0x7dd9d04f2abed08aa0,0x7600913de3112248c,0x9b7061e4759e744990,0x64759e7653dc85093,0xb72270454b3fa4a00f,0x45603b4051819f69fd,0x3d890e093a6aa84aa0,0x1360cc916bcced27bd,0x144d3e2cfc74f42449,0xebde3167d5fb97f0bc,0xdf7dd5ecddaa2d556d,0xaaf66e7450a39b6ae8,0xc4963289a4022e506f,0x74faa865ef18d3d9f6,0x810e5df3fc038167b5,0x3acb3daba024dcc30,0x1df6e6c840a72ef9fe,0xa1a726c326020600eb,0xed103ac8c069dfc610,0x4aa042003c0f9a77e9,0xbbd6a2e9bdc0603ed4,0xa147d08a9e3828c3fe,0xdfb4cefb00ec012212,0x300ab71f422b81da9c,0x32459451ed4f1c1462,0x428fe0d3c70518c7d0,0xa37710518c777d9f27,0xdb526e63d9fbdf22a9,0x249a2fd28415b18f36,0x4d9a38825efaf8094,0x28858e64e20134383e,0xdb00f864e7b9bec74d,0x32859059812c22c01,0xa6d17b68e38d2c8d83,0x3e9627dfbf7aec59f6,0xbda24fbf7ef55fafcd,0x55ee7ee4f9ef75eefd,0xfdfe10984b2f7b5aa7,0xf80d62ab5c4a83c2ef,0x301637e7ee1779692a,0x164c7c3b739fb840e1,0xa03588c48f7bda2e91,0x43225d00be2be1b515,0x60074297060e65ef3c,0x80d74eff1aa2f53c07,0x760328020a005f007,0x438a2c4efe96850e18,0xec812bc7393f2ce361,0x3d0af87545a80911a9,0xc18419fbdf11089940,0xa77f8f51f99f01f4a9,0x5803d0c048804206c,0x7945cb4d4287819481,0xd825f8f729e5dc6d28,0x4c9e8813a67ef7ced3,0x85a7f3160b0a20313,0x4ee9ef73380d336710,0xaa01b4d7dffad1444a,0xf81688d466b5e44d25,0xbe23d1409d891468a9,0x4aa792cf877013a7b5,0x8909566f73fb38804e,0xcc4cae97c2891ccec4,0x9d122417c867d9f63f,0xaef3133b805836f102,0xce64c07600913de373,0x19f23c8ba2951ca144,0x762951ca17f067c518,0x9d3c9b5d83894452a,0x41ab4c2487851403b9,0x4ed9f3bc4f92bdfdfc,0x640600049377104ada,0xf25df77dd773e70830,0x97cc4f20239b78814a,0xe47ccdc20d19a7b4ae,0x77af0fd5637cc4873b,0x56c0398c0ec4e20980,0x1f76c480851b960350,0xdf8810c35b4eed8086,0x3b684c039803a8c6da,0x5d545550d05ada7771,0x54a88b4077646e1238,0x82aa726da24fa35397,0x8890e09142bcc6ec98,0x12387595248f2b18b4,0x123d6f97e04d0a6993,0x3d1edd92bedd46faba,0x46f9be4dfa60e596e,0x505bcdfb4086007318,0xf1b33dc9bed6b63b02,0x6d8ec0940c1230f849,0xa0b6af6f4890720db7,0x5304]) (by decide+kernel)
def stopd9_9:=stops 40 [0x42fcb262ff80dfc07f,0x82fd7262fd3662fd36,0x62fd31c2ec1262ed30,0x5f842a62fd3582fc62,0x5fa69c5fa6585f9a4c,0xf2c2265fa6145fba4c,0xc2da5f89d962fc44c7,0x105e8518fe5828cbf2,0x2c5f96385d96045d96,0x9c5f96585b9a2c5b9a,0xd2fc3ec7f2c1f65f96,0xfcb05d97e65a3f9632,0xf8888fe22258bf0bb1,0x3f47f2c1fa5]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_9:stopL9 stopd9_9:=stopg9 (stoph 712 2659 [0x66c937d95fbc96e4df,0xda28e6fe34761d1bf7,0x1bbb534626f93c9be8,0xc72e29095808b60778,0x26c561fb6e8c631ddc,0xf6be02ae3669c4a2e0,0xd2f02242bfb26cac73,0x7339d73bc74bb4156e,0xd6f579be6f96b4ec0,0x5f6101f84bc052004f,0xed187cec073236f22b,0x380e61db6bc3fb5820,0xa1009703f85c4b03c,0x75691e39c02982eaf8,0x4bd35b8f8bb9dd879,0x5880e6051243ed701e,0xa74839471be2c28bf9,0xce21464601cc57b489,0x388344424c934a9a85,0x237da2043118a8703e,0xb950a2899dae04209c,0x69ae49f97f1be2cb0d,0x3569ae5d12146857b5,0xf6125dfb88944724e1,0x6c625d37c96378fc83,0xf9b3be55b5a024e914,0x90438c75748a380a6,0x625db5075db8e5448a,0x391d516d80280564e9,0x87f7448a3a2a0a2548,0xe663810c4555576d6c,0xea2e545c801041580,0x2b0571121c56de628f,0xd4eb7436a3e46abde0,0x1de8ee0e6fbce37ceb,0x9b7aa429017622e08e,0x74677ad6c7af326144,0x2bed9bf774cdf01ccc,0xf6d3c702f849d1c8d3,0x3b1fe614596781f5d1,0x18bc83d764e6e77735,0xf8e60eaf6f15af78df,0x75e85212ec45d31f0e,0xfe64da66de2b4dfc35,0x8ccf5a7f91f1bf8f1,0x7d501fcb4971be05f,0x4fc2c3182c31832a09,0x39203f9cd3052001fc,0x3e03f8c47a66952bcc,0x18ca20a4408bc077e0,0x46386310520235348b,0xc5564fd5813623fe8a,0x7c3f57d60b0c191c8,0x4865647180fe01362b,0x5479543ff7ab55882,0xf631a77710434c76f,0xceab46206302ed10bc,0x8be0b8780018c07ec,0x25c10d9ea1ef410a48,0x4b427095b499f2e5e1,0x6c31f5a310fe32b8ab,0xde6026c0cb001d068c,0x2e53a08ef059a04782,0x3e8ab2b8c6318f055,0x27e0b3808f46fc1968,0xe72b18e3631c61a769,0x32e39f57df666d1e7c,0x504bf823e046003c10,0x9c07a0c7f8cb4f1257,0xd03f55a20168c63212,0x784130cbc0160e7c06,0x4f5a7b12ae7823f158,0x5e7fdf68c54f1a88d5,0x938040177313b5ab79,0x589e4d93647cc5521c,0xeac554fc04e88efaa5,0x946cee2ab13cabcfba,0xcdb9501b4540d311df,0x78c0580bf18e01006b,0xc0e846103c309b5b1a,0xc06d0e6473a7f15ac4,0x2a03689b97f02b8726,0xda4f8d720e43d8c9f,0xf2fe47deb7be21579e,0xe218e26140bda3f7c9,0xf858e12cff26623101,0xadeff26d5732e691dc,0xd00400058154080b02,0x2ccf71fe7bcfbbec06,0x9c7cd80b02b13e5450,0x13e7e02cf9549c0583,0x7a80d408b188c6078a,0x53cbb9b72381c02c07,0x17e]) (by decide+kernel)
def stopd9_10:=stops 40 [0xa2c5f84a8fe58254bf,0x8ca8fe3ee3f96145fb,0xf9ac85ba138fe84a3f,0x8fe5ae3f8cc8fe6363,0xe63f8f08fe45e3f904,0x8515f9a717e6b317e4,0x3cae2feb0febab17f9,0x8feb8354bf5c2a65f9,0x85dae045dae105e86a,0xa5faeb05fae185fae3,0xbf5cb0bf34b8bf5c10,0x445717eb8c34bf5d38,0x47f5c2325fae4312fc,0x173a2fc46]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_10:stopL9 stopd9_10:=stopg9 (stoph 628 2803 [0x2be0209cef4b0d39f6,0x1acb0a0b090b012d67,0x7be588058781628587,0x2433f3cf96220b8200,0x1e307603685809696,0x801ef9aa99f5f4232,0x9216265a218094e37c,0x9fc23281e39a866000,0x507be213de0b3c0914,0x1f026c474a6e01242c,0xf9c6e12c582c54d755,0xabceb2c60c658b94de,0xb1a37a458c858c8f76,0x90b1d0b1c00470b1b0,0x2c7c2c78e61d547c0c,0x190b220b2131964053,0x303c8290cc4011c54b,0xc168012313b8466002,0x225e011c7a52baf279,0xe0b0331b075cd7019,0x52a1e48acb190b130b,0xaa592859205919ef79,0x70d345930f32fb569f,0xa87962b0f28c74fcb2,0xe609ffbe3493c69e44,0x7cd34496503c495561,0xaaab0f342ca47992be,0xb250b2a0b2a15abefd,0xac3ce0b2b0b2a39f54,0x582bf7eba3e7c9de14,0xbf34cde3965c165a16,0x3c2cc42cc054b2f0de,0x599068a77d63119c0f,0xa823401e8059a05998,0x2cd8579368dde5ae59,0xce401242ce02792cdc,0x2d1bc414c8466f5d52,0x423481e89cc0530049,0x6c9d72ce83413b89dd,0x23859e04f259d8af2,0xf2053309cdebaa59e8,0x41b2cf8275fd73b686,0x67a477695a2351c87a,0x8cd87e59f9ef57ae,0x685bcef5f9e659905a,0xc67335f9e7f196820a,0x9011c572cccfbe55f7,0xe60a701b2d002cd057,0xebd1808e79e477650d,0x67fe8b440b430b4239,0xfed0a7208d607aa07a,0xa30180017f85a29fca,0x4685a405a385a305,0xa605a585a505a48055,0x5fe125a7004585a685,0xc02a80234d7fb86000,0xc8b520b510b50152d3,0xaa80459c96a816a67f,0x80f580f500234275e5,0xfd214e812b811b002a,0xf85a022cd6d6b8bf85,0xab0055091a49132cb5,0x5ac804585ac05ab85,0xaf05ae85ae05ad85ad,0x4195410905a285af85,0x325485eebfdc09e00a,0x8013c16c0060005fe7,0xe83d739ebd996c2014,0x16c616c416c416c07e,0x310f9d81b416ca16c8,0xaa5b41ef565b380e5b,0x5fb20f6003685787fc,0xd416d26396c619cb5a,0xdb4f4b6c0b6b29dd96,0x40f640fcb6f292db82,0x24168c5bfaa14ec11b,0x16e216e016c616c404,0xb7300a400740b721af,0x78e76100fc7e8853c0,0xc8060e04f016ac168e,0x96e816e016e016d216,0x278d72dd82dd43dca,0x9a14f401f401d02ddc,0xab85a41df9d7403f1f,0x85b505b28184013c85,0x9a4b780b72a5b885b8,0x4009d0b58053e0b790,0xcb7c152dec2de8e4b7,0x672d6414fca4ed5e5e,0x5ad0eb22df82692df4,0xf0b5b054039fbe0368,0x82e0454b8039f24b7,0x580b853d2e102e0c2e,0xa8273e7c0a4009e00,0x33a05c30a932d70755,0x84d2765ae9480da7be,0x97107be03685a485c3,0x35ef492e242d28e6a,0x71400b016101710170,0x4f05c29e971817161,0x8afa5a59cc9f3e0520,0x3b2d30a55f7fff45c6,0xc71ff22e342c202dc8,0xf549f9f2c20e4dfbe5,0xd44f68c46e03da0efd,0xd0b7c0b780b750b721,0xddcc0490b860b810b7,0xd72dac2d78e]) (by decide+kernel)
def stopd9_11:=stops 40 [0xe68feb8734bf5c28bf,0x20bf10d8bf5c3c25f8,0xbf103565f8798fe1e6,0x2fc417f97ea87f5420,0xbf1012a5fea1ff508,0xfa082fc410497e2d62,0x5f88385d82105df41f,0xf085105f88b05f8c10,0xf1138bf10b0bf3420b,0x156487b1028bf7420b,0x1560a7176681176301,0x4e2ecd1c2efd0f6085,0xb91fc4b47f08f1fce,0x1007f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_11:stopL9 stopd9_11:=stopg9 (stoph 1017 2959 [0xcc79125cf5c0471bd6,0x3ee6024803f1c9ae49,0x41c9b0124e407e1574,0x2488929c531238082a,0xbdcf5cc3eb00fc2ac0,0xa0d817bfa03f1cace8,0xc0312daec2f102e002,0x19c88170015005c205,0xde00ee07b63bebc960,0x3d80772db1baff4588,0xd0e7609b0c3bdd43ee,0x7e10916841c12c6e0e,0xbdedd788b812e01420,0xd04b9f1c69ceda71d2,0x9b18fee1fabcb2bf7,0x971695aff634eee2,0xedb5f6c405305d80a1,0x1dc637d2581e1c1400,0x8c217081701ecb8f60,0x4626ec05180591ef07,0x80591ee1098c4b00de,0x6f079c18704222e051,0xb0840083cf725b9c0,0x34f339015688e007b8,0xd7bebc2e102e01b9da,0x4556028c02c8085080,0x44f725806f3988e0a3,0x11c4028c0f7402c808,0x1201bc1e741c1812c4,0xc02c842d28abdf815c,0xf7fd68c620378d1028,0x761743d0fefb38bc49,0xed3e3170f787701b46,0xf8f90f1bb9ef6d6747,0x553008b804a01d873,0xc379f0854fb6376763,0xce4152411c800940f7,0xd3b379479e07040961,0xff3f2309b9f465234b,0xfcfb33b4bdbec4d17b,0xe740a9408e607c04a2,0xdaaae5338f3e0e0a30,0x4cc5efc40ec05cdf3e,0xdff127d178f3ecfcb4,0x2519f7d80da5accfcf,0xfefb33b0b9a8810000,0xdf7fd17f623a01f08e,0x6f3fbdb71ec01296d8,0x4c3b3987da45f9f6dc,0x60b87c41a02c010b0c,0x701604ad7a4f6b38a9,0x5a805839f0284025c1,0xaff7fe24fbaf6b393a,0x574773d3fb5c04705d,0x1f18ee0249c80a61ae,0x27a02988cd1623a88e,0xdc6f4bbdb5180a6009,0x9cb04cf5bf5dc740e9,0x47189b63ce1ae029,0x2b88ec2387c85bc217,0x9680a60f400e0e0a9c,0xcb4af333bfe07b0023,0xcdac07b097a011c014,0x38402a788cd808e313,0xc0238ab2e0ace40298,0x44917a7751e0bc4afc,0x28420d00e82de71c1,0x1014c46d584bf1ce67,0x87090550182240026,0x2112669724e6aa555a,0x179173805318097231,0x65cf7828a25753eadc,0x8871ce43c2e44201f4,0xb510e140aa2044a234,0xe24424dd2ec9d154ca,0xdec45e967cfb82f325,0x122e1f2804e811310e,0x9d09cbb38f420aa43,0x4fccfcfb6b5859d85c,0x35ad17bfc0d3091964,0x89c47a5cf44efb0bd0,0x7154c11dc0f98034c0,0xf80da0bb8eb59cee56,0x7701b408a0876749de,0x368ed2b59d89170f9c,0xd5e6e38dc2f52d65c0,0xc2291805825d9a30be,0x2aa023c18f87d073e7,0x973e34e04b5a8e39d8,0x7bfec3e135474a0a50,0xbd6893cf8ba059dad1,0xc5bcfb38142012e294,0x45d5a2fcdef1bc385e,0x87d273016008a88767,0xddf4cee356b38aaa0b,0xefdacecd4442e02c04,0xeff17f7d377ac4da2f,0x59c01194beefb667e7,0x7d43bfbe1159f68d5,0xfa8aa9ded188f20046,0x2f7b275a2f690e29de,0x708b0e404900531575,0x2c55b2911e8470fac7,0x7e80492aa40298c4da,0x35d9d80532ff7fd072,0xff81c2008e3136c77a,0x1667e370bdcb742cce,0xa6727e25bdce0705,0xecc7c3ec39845a008e,0x83d108c70b055c2911,0x4140238c5aab15a029,0xf7dace5f805300e11,0x1461188114459f1020,0x5caf0438602ba81990,0xc51f1489484c827b15,0x103280ccc0a3c03308,0x7bd55eaf342bc0af26,0x148005b0c9b8a74c9a,0x9a15e454c2050019a0,0xa8288d3a0b00459357,0x233a918805a2a5a55c,0x2b0551440c0185852,0x1114e0cd40a448ab21,0x18468f2d616fcd22c,0x63833602921950334,0x281958ab08438682c3,0xab40f85df17a95a4d4,0x526440941a20618d6f,0x52c350e1c0b0e066e0,0x181c61257d356a0b56,0x446c390b141daa2157,0xb02d787cb1261a7816,0xb5d859618676158062,0xc7e7bc51385530ac69,0x7988bce7bd5e209530,0x7154ca8b2e2b0ce062,0xc85971587da1368614,0x2571a09b950c2c5562,0x96561f704c339009d,0x2b809d21858aa54338,0x52e01a04ee63457ad,0x47a3059903ef158674,0x91316ed432b1558b25,0x6bd13554ee0340687]) (by decide+kernel)
def stopd9_12:=stops 40 [0xfcaac7f5db1fc98c7f,0x87f1ad1fc6bc7f42b1,0x3f9a0872fcd04296f3,0xfcd6e2fc9acd17e10e,0x444d17e26e3f9a1372,0xa717e1a63f9a0d32fc,0x8517e69d17e6a716e6,0xa2ab2ffc0fe6bc17e6,0x7ea43f89e8fc27a3f9,0xcd0fe1563e8558ff48,0x79c5fce08d2fe72c2d,0xc5fce1852fc79c7f1e,0xf8d8ce2fc5c47f1719,0x3623]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_12:stopL9 stopd9_12:=stopg9 (stoph 538 2353 [0xab2ff8314c314825ad,0xa1f8019d814c00928a,0x18a813c94681392705,0x5609e5eed3676a98aa,0x24e4e491b3b54c570c,0x2c1ef5649d0a980433,0x818b212afbe30b1e46,0x7bcb684870c5a15867,0x1bc8df4ac3f1098914,0xd15300c2df82a4896d,0x316c561f904c33d006,0x1b428d424ec5433c09,0x38afbfe98b82b2f440,0xb054c5d15fbe24e824,0x29a00ad0c5d09ed02,0xf16aa62c01f98ac33e,0x6300056862e062f862,0x2577a46310630862e8,0x60e94fa318ce151262,0x41224a7d0a632062f0,0x1d1389d03cc0cfc319,0x5e4c661f442439bcae,0x3e01fa04baaabc4a20,0x58c4fa2a9d718b8642,0x427b027ac25e812881,0x7803cc30142dfc2d0,0x318c31a0319c30f03,0x3884a98d212f62b028,0x354a27a4e7cc6a0489,0xb40500ad9f31aca7d1,0x84f08849a0c448ecf7,0x776636062f860f8635,0x8dc8892bf957045ef5,0x3bb30f430800578c72,0xc085839cf98dc18da5,0xae41995d673e57185,0x19cc6f0c600c210b07,0x480e7cb070c70033f,0xa6c17e7d9f9f7df17,0x9f8cec5a11f40fd43b,0x9005c00570051c04,0x62a6390638861f0611,0xf6152bac31d0ded18e,0x4e730fc308cb447e03,0xb4319cde1730d000a7,0xc751531c4d72bb031,0xd040a783754c770c76,0x2bb431b831a0ddd730,0xdd973579309031c8d7,0xbc05082bb831b03190,0x80a7c0508e55309431,0xc7809dd52bc9b0d0,0xc0601420c790a93094,0x7f02be5531dc54c260,0xa3de51c84a384a18a8,0x531ec579aacfd2bcc7,0x3562a894709430c7c1,0xc7d00a215301c2e08c,0xee895fbcc7e31c3430,0x91218fe09102be7b4a,0xc81a210e1500051048,0xda57735ba20fe8561f,0x409dd09dc097c26d53,0xc8000a20c080b830a9,0x36a577346410acc810,0x90b840a940c832b05,0x4c84034502a100580c,0x474128807f62b0d0c2,0x15abcffa55f85c28a9,0xacc880c870c860c85,0xa147612fa128a2a1fe,0x57e1618191200b0152,0x49a0c44aee29581401,0xba18ba2b579f122424,0x65a62e863106450a98,0x4b42bc83230da5191,0x267687fa2b0d180a8c,0xb6223234a1d5af650,0xe6093a191a184e191c,0xbf7929044295815818,0x880185023f7579c8d2,0xac15890e191618e61,0x276556991e2354a5a0,0x46148648977bda3240,0x90243962267cc902c4,0x89126ce99f361a3864,0xc0ff83b57dc9c9a793,0x688c4f68ecc5b4211f,0x988218541814152c11,0xe192618e816207becf,0xf92923d890007fe068,0x7f9365f2057985881e,0xa0621061588fdf57de,0x646063]) (by decide+kernel)
def stopd9_13:=stops 23 [0xe2fe72ed97f38254bf,0x17eea717e19e3f867c,0xbf42d1fd0b5d17f385,0x16f745f87a8fee83d4,0x2a23f8a8ba2fc5bc7f,0x871fc61c517ee8515e,0xfd8517f087f8428bf1,0x2ce3f8b38a2ffb0f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_13:stopL9 stopd9_13:=stopg9 (stoph 407 3039 [0x39e8bdf33d1d6ad7b6,0x1c7264a8a985819283,0xdf2a99280296192219,0xb4325c4664b0011949,0x3c9b0d200a94052c30,0x93229089e954a99301,0x7cab6985c181602961,0x85553254474839a6b1,0x2d718bc19dc326c326,0x5e521a4815300a5066,0xefbd9b3270d7e7998,0x4e94abe7de6e944030,0x269d7327867ee03006,0xe5df327ce79c2a719,0xd86943332843280023,0x83be48e2419443dd3c,0xe44003986960550011,0x962e87130630291204,0xef98181969464a3ac5,0xca31ef9e6024864f8,0x9cc04935cca50ca4,0x3038a0318948904722,0x4d1950069412653865,0x3603f05f600248a2aa,0x652803f06548642579,0x18c8e61a601559cfae,0x319824182011caa652,0x192a9243890499542a,0x64a9c9b303432ac321,0x8361a6815600a60af2,0xc64ced327c1c5418d,0x195872adaccca5014c,0x6370dd332b4579958,0x5701589aecd937c71a,0xf995e0c7c23c9f9366,0xb0df30c0959e357b26,0x6580afded1a37c71,0x24cac39a66f1d5e3c,0x2cc14cb20bf32c432b,0xd832d49434f1932d03,0xfe5532e01c6032dc32,0x8e0e4d97e1568c9bea,0x3155b57a31c7018e41,0x90bfe55e61892abcbf,0xa6c3500cbb0cba0cb,0x80197e197c197a1978,0x4a8695ea99820e3219,0x21c880606a2055c17e,0x3c0e3a0c760c740a24,0xa7b53dca5d52f2578e,0x557981c50e2fcc44a1,0x32c432b4e4c9a0c750,0x370abc011c673308d7,0x9988069e05625b330c,0xb014c1c7c18f027e4d,0x866286e60230d008e5,0x5800238f66191ae029,0x401a804fa663866301,0x3d19c4853910103666,0x424d12971520872006,0x6485faf67f18480471,0x380a6720239ae66506,0xc99841964193618ec3,0x3e0d86a4056c02b62b,0xc080a1866180871806,0x7ea8f4a8e321996090,0xc7715e4d981e19981]) (by decide+kernel)
def stop_d_9:=(((stopd9_0 ++ (stopd9_1 ++ stopd9_2)) ++ ((stopd9_3 ++ stopd9_4) ++ (stopd9_5 ++ stopd9_6))) ++ ((stopd9_7 ++ (stopd9_8 ++ stopd9_9)) ++ ((stopd9_10 ++ stopd9_11) ++ (stopd9_12 ++ stopd9_13))))
theorem stop_l_9:stopL9 stop_d_9:=(LevelN_append (LevelN_append (LevelN_append stopl9_0 (LevelN_append stopl9_1 stopl9_2)) (LevelN_append (LevelN_append stopl9_3 stopl9_4) (LevelN_append stopl9_5 stopl9_6))) (LevelN_append (LevelN_append stopl9_7 (LevelN_append stopl9_8 stopl9_9)) (LevelN_append (LevelN_append stopl9_10 stopl9_11) (LevelN_append stopl9_12 stopl9_13))))
def stop_x_9:=toC16 stop_d_9
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_9:543=stop_d_9.length:=by decide+kernel
def stop_d_10:=stops 29 [0xf3c3d941edf0fe807f,0x42c7f483f841fc2a47,0xa1fc00fe15e3fc41fc,0xe41fcb0fe987f1c3fc,0xd821ec40feb87fcc3f,0xf0851fec0fe307f383,0x7f743fce1fd60fe687,40]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nl:=543) (nx:=stop_x_9) (stoph 898 466 [0x8acaa314dd3272983f,0xe993f5ef650533843f,0x41346315c13462ab23,0xf121e0fe318c62a6a5,0xd18c58b4d18aaca424,0x2ea31559329297707e,0xaaa68c62cea8c43f8b,0x1134624ba072fc9bde,0x2dabdf18c6318c6316,0x8b489a2ad4f57e5f13,0x545587f156318c631,0xcdfa68c62b39ef6be7,0x3f68c5568b04df2b65,0x7bd9cb467a68aadc78,0xc63157826bbc316613,0x55a318c63125fc4d18,0x53cab95bb4bdf3453f,0xda7bdf1529a318c631,0x6318c6318c5b737ea5,0x1f7bae9587f13fcab4,0xcc62f4ab4625bbff13,0xaace8bc4995fbd8a45,0x28d1a2a3c518c63c4c,0x90927ebdcafae2411b,0xd155a49519053462c1,0x59f84dcfbcd14c1faa,0x318c63194916eabd15,0xe241d039524d1528d9,0x5ed18ab30a8aac6e32,0xa3155a4a52d234d347,0xcb5ed18abdb7463739,0x27115ca59462236120,0x9af47eb5d6f892449a,0x18c502a12dc5f9a26f,0x537235d4f49a318c63,0xc4fa92523b6f15e8c1,0xfda310097e6891e25,0x4d2126f7b46774c8a2,0xdd18c49e44ab18c6a0,0xfbb41e85c63a0719e9,0x5a8254ea0fd9134d18,0xe51d177f9f449a4d15,0x51690048aa50d7bb27,0x1e21112c8cf46c23a9,0x18c54729ea3d4bac77,0x60fca73be8c6318c63,0x3ef69d53556abe4a42,0x368a637fef3190a2a9,0xa91e56425dd7baff46,0x2cd1688ed47b242156,0xe3bc7ba375eebfc47a,0x4a120fda318c63189c,0x260a3ed22c95a58aaf,0x45a54a35155d32de9a,0x6318c62539875aeddc,0xa528ab0fe2ab46318c,0xd715cb2ce91dcb8864,0x25cdaeafdeab3109b5,0x4812a9e25451b8c43f,0xc2d33e9fde788d473a,0x27cad64a9ab4107ed1,0xb23191b68e949124b9,0xd16bd47bdf11e8ae57,0xd18c620168af299914,0x9307e77a318c53732a,0x579231c1fc5a84d164,0x14c57d169cd155afc,0x12c8b044bca70507f1,0x6a23b120290f4a4255,0xa0e95d6fbbf1428b54,0xf7b389bb598a8c6318,0x548bf5a024652a0956,0xa8c682abaa765e2051,0x2ad0a70165cb454d76,0x9e21515c8c348ea551,0x24e0ac414782bbac76,0x191fe9555d458a4ada,0x92e65cdb3888457a3,0xfafc1fa9e954f57319,0x411b6a138eae15157e,0xc4622cd19495b4be26,0x6d3a71968e8af35ee1,0x51688ca465a562c7a5,0xcfc4bf37e6e3c46223,0xc0256c9ac653569ca5,0x550848f24a92bc95f4,0x68f3e23916c8cc478a,0xeabdabb5f45404caa2,0x96e35d1c3cc7b9f74d,0xaa579a3100e0443190,0xb784defc492b0fe318,0x851c49744d4a7053c0,0x77ae2251468a446623,0xf7e2b4268ab2a2bba7,0x504b717e57972efcd1,0x1a6d539a9ec5155473,0x8ed48a24ad29a9804d,0xb5dab88644aa2bd1b0,0x51c099e35cc39a73ae,0x48b96d91b7393dab96,0x254a314f129c9714ab,0xf47ff1348b446d23c9,0xb137bfa57ef83d73bb,0x4b900f049a428b9a72,0x42bf744047229628a8,0x804738a50155e7455e,0x52ada27191b7793fa,0x47323f971493d4af26,0x9dc52011c22d14c8c0,0xddc52c8d1be65f66ef,0x10123cab958]) stop_cfg stop_l_9 stop_n_9 rfl (by decide+kernel)
def stop_x_10:=toC16 stop_d_10
set_option maxHeartbeats 0 in
theorem stop_n_10:29=stop_d_10.length:=rfl
def stop_d_11:=stops 1 [63]
set_option maxHeartbeats 0 in
theorem stop_l_11:LevelN true stop_T 11 stop_d_11:=levelStep_fast (nl:=29) (nx:=stop_x_10) (stoph 19 466 [0x2ba28c628ba6f7c43f,0x46318c6318c6]) stop_cfg stop_l_10 stop_n_10 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 12157898859776573371
def wit : Circuit := ⟨[⟨.or,[3,0]⟩,⟨.not,[6]⟩,⟨.or,[3,2]⟩,⟨.or,[1,6]⟩,⟨.and,[5,0]⟩,⟨.and,[4,8]⟩,⟨.and,[4,2]⟩,⟨.or,[7,11]⟩,⟨.or,[5,13]⟩,⟨.or,[1,12]⟩,⟨.and,[9,14]⟩,⟨.and,[10,15]⟩,⟨.not,[16]⟩,⟨.or,[18,17]⟩],19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 0) (p1 := 2) (p2 := 3) (p3 := 23) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127669__k14

theorem PEqualNP.Outside.V_meta_127669__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12157898859776573371 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12157898859776573371 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127669__k14.upper, PEqualNP.Outside.V_meta_127669__k14.lower⟩
