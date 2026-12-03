import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129472__k13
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
def p0 (z:Nat):LN->B | []=>false | x::xs=>bif Nat.beq x z then true else p0 z xs
theorem p0_eq (z:Nat) (l:LN):p0 z l=l.any (Nat.beq · z):=by induction l with | nil=>rfl | cons x xs ih=>unfold p0;cases h:Nat.beq x z<;>simp only [List.any_cons,h,bcf,bct,Bool.false_or,Bool.true_or,ih]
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
def canon (d x:Nat):Nat:=let dx:=Nat.xor d x;bif Nat.blt dx x then dx else x
def u1' (m:Nat):LN->B | []=>false | x::xs=>bif Nat.beq x m then true else u1' m xs
theorem u1'_mem {m:Nat} {P:LN} (h:u1' m P=true):m ∈ P:=by induction P with | nil=>cases h | cons x xs ih=>unfold u1' at h;cases e:Nat.beq x m<;>rw [e] at h;exact .tail _ (ih h);exact (be e)▸.head _
def u1 (d:Nat) (P:LN) (m:Nat):B:=u1' (canon d m) P
def u2 (d:Nat) (P:LN):LN->Nat->Option Nat | [],a=>some a | v::vs,a=>let m:=Nat.land v d;if Nat.beq m 0||Nat.beq m d then u2 d P vs (Nat.add a 1) else if u1 d P m then u2 d P vs a else none
def k7b_2 (k:Nat) (r:LN) (a b z:Nat) (u v:B):u0->B
 | (d,cL,cp,P)=>
  match u2 d P r 0 with
  | none=>false
  | some s0=>
   let ma:=Nat.land a d;let ca:=Nat.beq ma 0||Nat.beq ma d
   if u&& !(ca||u1 d P ma) then false else
   let mb:=Nat.land b d;let cb:=Nat.beq mb 0||Nat.beq mb d
   if v&& !(cb||u1 d P mb) then false else
   let mz:=Nat.land z d;let cz:=Nat.beq mz 0||Nat.beq mz d
   let s:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif u&&ca then 1 else 0) (bif v&&cb then 1 else 0)))
   if cz||u1 d P mz then Nat.blt (Nat.add k cp) (Nat.add cL s)
   else (u||ca||u1 d P ma)&&(v||cb||u1 d P mb)&&Nat.blt (Nat.add (Nat.add k cp) 1) (Nat.add cL s)
def u9 (_ :LN) (T:Nat) (c:u0):Prop:=
 ∃ (f:a4->a4) (rt:L a3) (bk:L (f5 a4)),(∀ r,c1 (f r) (m4 c.1)=true)/\¬f9 (q3 f (h8 (m4 T)))/\g4 (rt.map h8) c.2.2.1 bk/\t0 f bk c.2.2.2/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->c.2.1<=p
theorem v0 {R T c k r a b o u v} (hc:u9 R T c) (h:k7b_2 k r a b (n0 o a b) u v c=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 rcases c with ⟨d,cL,cp,P⟩;obtain ⟨f,rt,bk,dm,nc,hr,hP,lo⟩:=hc;unfold k7b_2 at h;dsimp only at*
 have av:∀ {b' w},t0 f b' P->(u3 d w||u1 d P (Nat.land w d))=true->g2 b' (r9 f w):=fun {b' w} hP' hv=>by
  simp only [u3,bo] at hv;rw [<-t1 dm w]
  rcases hv with (h | h) | h
  · rw [be h];exact .inr (.inl ⟨false,funext fun q=>(n1 (f q) 0).trans (bz _)⟩)
  · rw [be h];exact .inr (.inl ⟨true,funext fun q=>dm q⟩)
  · have hm:=u1'_mem h;unfold canon at hm;dsimp only at hm;cases hb:Nat.blt (Nat.xor d (Nat.land w d)) (Nat.land w d)<;>simp only [hb,bcf,bct] at hm
    · exact hP' _ hm
    · have e:=hP' _ hm;rw [show r9 f (Nat.xor d (Nat.land w d))=f6 (r9 f (Nat.land w d)) from funext fun q=>by have hd:=dm q;rw [n1] at hd;unfold r9 q3 h8 f6;dsimp only;rw [n1,n1,n4,hd,Bool.true_xor]] at e;have e':=h1 e;rwa [g9] at e'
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
     obtain ⟨⟨a',b'⟩,lt⟩:=h
     have ha':(u3 d a||u1 d P (Nat.land a d))=true:=by cases u <;> first | (simpa only [bfo,u3] using a') | exact hka rfl
     have hb':(u3 d b||u1 d P (Nat.land b d))=true:=by cases v <;> first | (simpa only [bfo,u3] using b') | exact hkb rfl
     obtain ⟨n,n1,n2,n3,n4⟩:=t7 o a b hr hP (av hP ha') (av hP hb')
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
def mkCut (u:B) (Z:L SliceD) (c:Nat×L N3):u0:=let s:=Z.getD c.1 (0,0,[],false);(s.1,s.2.1,c.2.length,(r7 u (r8 s.1 s.2.2.1) c.2).map (canon s.1))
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
 have b2':t0 f bk ((r7 true (r8 (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1) q.2).map (canon (Z.getD q.1 (0,0,[],false)).1)):=fun v hv=>by
  obtain ⟨x,hx,rfl⟩:=mm.mp hv;unfold canon;dsimp only;cases hb:Nat.blt (Nat.xor (Z.getD q.1 (0,0,[],false)).1 x) x<;>simp only [bcf,bct]
  · exact b2 x hx
  · rw [show r9 f (Nat.xor (Z.getD q.1 (0,0,[],false)).1 x)=f6 (r9 f x) from funext fun r=>by have hd:=dm r;rw [n1] at hd;unfold r9 q3 h8 f6;dsimp only;rw [n1,n1,n4,hd,Bool.true_xor]];exact h1 (b2 x hx)
 exact ⟨f,rt,bk,dm,nc,by simpa only [mkCut,Nat.zero_add] using b1,b2',lo⟩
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
theorem aa9_in {l:L t} {b:L t} {x:t} (hb:b ∈ toC16 l) (hx:x ∈ b):x ∈ l:=by
 have gm:∀ {l:L t} {k a b x},b ∈ aa7 k a l->x ∈ b->x ∈ a\/x ∈ l:=fun {l}=>by
  induction l with
  | nil=>intro _ a _ _ hb hx;unfold aa7 at hb;cases he:a.isEmpty<;>rw [he] at hb;rw [bcf,ms] at hb;exact .inl (mem_reverse.mp (hb▸hx));cases hb
  | cons _ _ ih=>
   intro k _ _ _ hb hx;cases k with
   | zero=>rcases mc.mp hb with rfl | hb;exact .inl (mem_reverse.mp hx);exact (ih hb hx).elim (fun h=>.inr (ms.mp h▸.head _)) (fun h=>.inr (.tail _ h))
   | succ=>exact (ih hb hx).elim (fun h=>(mc.mp h).elim (fun e=>.inr (e▸.head _)) .inl) (fun h=>.inr (.tail _ h))
 rcases gm hb hx with hm | hm;cases hm;exact hm
def toC256 (l:L t):L (L (L t)):=toC16 (toC16 l)
def aa82 (cs:L (L (L t))) (i:Nat):Option t:=match aa8 cs (Nat.div i 16) with | some b=>p5 b (Nat.mod i 16) | none=>none
theorem aa92 {l:L t} {i:Nat} {x:t} (h:aa82 (toC256 l) i=some x):x ∈ l:=by
 unfold aa82 toC256 at h;cases hb:aa8 (toC16 (toC16 l)) (Nat.div i 16) with | none=>rw [hb] at h;cases h | some b=>rw [hb] at h;exact aa9_in (aa9 hb) (p6 h)
abbrev Tabs:=L u0×L y3×L LN×LN×LN
def Tabs.cuts (t:Tabs):L u0:=t.1
def Tabs.kws (t:Tabs):L y3:=t.2.1
def Tabs.perms (t:Tabs):L LN:=t.2.2.1
def Tabs.mts (t:Tabs):LN:=t.2.2.2.1
def Tabs.xts (t:Tabs):LN:=t.2.2.2.2
abbrev q0:=Nat×Nat×Nat×Nat×Nat×L (L u0)×L LN×L (L (L LN))
abbrev ST:=Option u0×Option u0×Option u0×Option u0×LN
def k7o (k:Nat) (r:LN) (a b z:Nat) (u v:B):Option u0->B | none=>false | some ct=>k7b_2 k r a b z u v ct
def ab0nx (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,_,_,n1,nl,_,ps,nx):=c
 bif Nat.blt i n1 then false
 else let d:=Nat.sub i n1;match p5 ps (Nat.div d nl),aa82 nx (Nat.mod d nl) with | some l,some s=>let kd:=p1 r a b z u v;Nat.beq kd.length s.length&&(bif l.isEmpty then kd.all (p0 · s) else kd.all (fun w=>p0 (x4 l w) s)) | _,_=>false
def ab1:L N4->LN | []=>[0] | (_,_,_,kw)::ws=>match ab1 ws with | []=>[kw] | sf::sfs=>Nat.lor kw sf::sf::sfs
def ab2s (c:q0) (pq:LN) (a b z:Nat) (u v:B):ST->Option ST
 | (ct0,ct1,ct2,ct3,rest)=>
  if k7o c.2.1 pq a b z u v ct0 then some (ct0,ct1,ct2,ct3,rest)
  else match rest with
   | []=>none
   | 0::tl=>if k7o c.2.1 pq a b z u v ct1 then some (ct1,ct0,ct2,ct3,tl) else none
   | 1::tl=>if k7o c.2.1 pq a b z u v ct2 then some (ct2,ct0,ct1,ct3,tl) else none
   | 2::tl=>if k7o c.2.1 pq a b z u v ct3 then some (ct3,ct0,ct1,ct2,tl) else none
   | h::tl=>
    let i:=Nat.sub h 3
    if Nat.blt i c.2.2.1 then
     match aa8 c.2.2.2.2.2.1 i with
     | some ct=>if k7b_2 c.2.1 pq a b z u v ct then some (some ct,ct0,ct1,ct2,tl) else none
     | none=>none
    else if ab0nx c pq a b z u v i then some (ct0,ct1,ct2,ct3,tl) else none
def ab2 (c:q0) (rl:Nat) (pq:LN) (a b z:Nat) (u v:B) (m:Nat):Option ST->Option ST
 | none=>none
 | some st=>if Nat.blt c.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m c.1) then some st
  else ab2s c pq a b z u v st
def ab3 (c:q0) (rl a b z ka kb kR kz:Nat) (pq:LN) (st:ST):Option ST:=
 let m:=Nat.lor kR kz
 ab2 c rl pq a b z false false m (ab2 c rl pq a b z false true (Nat.lor m kb) (ab2 c rl pq a b z true false (Nat.lor m ka) (ab2 c rl pq a b z true true (Nat.lor m (Nat.lor ka kb)) (some st))))
def k7b_1 (c:q0) (rl:Nat) (s:LN) (a b z ka kb kR kz:Nat) (pq:LN):Option ST->Option ST
 | none=>none
 | some st=>if Nat.beq z 0||Nat.beq z m5||p0 z s then some st else ab3 c rl a b z ka kb kR kz pq st
def ab4 (c:q0) (rl:Nat) (s:LN) (x y:N4) (kR:Nat) (p q:LN) (st:ST):Option ST:=
 let (a,ua,va,ka):=x;let (b,ub,vb,kb):=y;let pq:=p++q
 let h:=k7b_1 c rl s a b (Nat.land a b) ka kb kR (Nat.xor (Nat.land ua ub) (Nat.land va vb)) pq (some st)
 let h:=k7b_1 c rl s a b (Nat.lor a b) ka kb kR (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) pq h
 let h:=k7b_1 c rl s a b (Nat.xor a (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) pq h
 k7b_1 c rl s a b (Nat.xor b (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) pq h
def ab5 (c:q0) (rl:Nat) (s:LN) (x:N4) (p:LN):L N4->LN->LN->Nat->ST->Option ST
 | [],_,_,_,st=>some st
 | y::bs,_::q,_::sfs,pk,st=>
  let sf:=match sfs with | z::_=>z | []=>0
  match ab4 c rl s x y (Nat.lor pk sf) p q st with | none=>none | some st'=>ab5 c rl s x (y.1::p) bs q sfs (Nat.lor pk y.2.2.2) st'
 | _,_,_,_,st=>some st
def ab6 (c:q0) (rl:Nat) (s p:LN):L N4->LN->LN->Nat->ST->Option ST
 | [],_,_,_,st=>some st
 | x::as,_::q,_::sfs,pk,st=>
  match ab5 c rl s x p as q sfs pk st with | none=>none | some st'=>ab6 c rl s (x.1::p) as q sfs (Nat.lor pk x.2.2.2) st'
 | _,_,_,_,st=>some st
def ab7 (bm pn rm:Nat) (P Q:LN) (w:Nat):N4:=let u:=aa0 bm pn w P;let v:=Nat.mul (aa0 1 2 w Q) rm;(w,u,v,Nat.xor u v)
def ab8 (c:q0) (i0 i1 i2 i3:Option u0) (T bm pn rm:Nat) (P Q s hs:LN):Option LN:=if !(p7 s&& !(p0 T s)) then none else let wi:=s.map (ab7 bm pn rm P Q);match ab6 c (s.length - 2) s [] wi s (ab1 wi) 0 (i0,i1,i2,i3,hs) with | some (_,_,_,_,hs')=>some hs' | none=>none
def k7b_0l (c:q0) (i0 i1 i2 i3:Option u0) (T bm pn rm:Nat) (P Q:LN):L LN->LN->B | [],_=>true | s::ss,hs=>match ab8 c i0 i1 i2 i3 T bm pn rm P Q s hs with | none=>false | some hs'=>k7b_0l c i0 i1 i2 i3 T bm pn rm P Q ss hs'
def k7b_0 (c:q0) (T bm pn rm:Nat) (P Q:LN) (Ws:L LN) (hs:LN):B:=
 let cs:=c.2.2.2.2.2.1;k7b_0l c (aa8 cs 0) (aa8 cs 1) (aa8 cs 2) (aa8 cs 3) T bm pn rm P Q Ws hs
def ab9 (u:B) (T k n0 n1 nl bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (_ :L (L y4)) (ps:L LN) (nx:L (L (L LN))) (Ws:L LN) (hs:LN):B:=
 u&&k7b_0 (am,k,n0,n1,nl,cs,ps,nx) T bm pn rm P Q Ws hs
abbrev TabsP (u:B) (R:LN) (T:Nat) (t:Tabs):Prop:=
 u=true->(∀ c ∈ t.cuts,u9 R T c)/\t.perms.all (x6 T)=true/\t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true/\t.xts.all (fun n=>Nat.blt n 64&& !(T.testBit n))=true
def ac0 (T:Nat) (t:Tabs):B:=t.perms.all (x6 T)&&t.mts.all (fun p=>Nat.blt p 64&&m6 T p)&&t.xts.all (fun n=>Nat.blt n 64&& !(m6 T n))
theorem mkTabsP {u R T t} (hc:u=true->∀ c ∈ t.cuts,u9 R T c) (h:ac0 T t=true):TabsP u R T t:=fun hu=>by simp only [ac0,m7,ba] at h;exact ⟨hc hu,h.1.1,h.1.2,h.2⟩
abbrev q1 (t:Tabs) (k:Nat) (nx:L LN):q0:=(2^(t.mts.length*t.xts.length) - 1,k,t.cuts.length,t.cuts.length+t.kws.length,nx.length,toC16 t.cuts,t.perms,toC256 nx)
def u9o (R:LN) (T:Nat):Option u0->Prop | none=>True | some ct=>u9 R T ct
def stOk (R:LN) (T:Nat) (st:ST):Prop:=u9o R T st.1/\u9o R T st.2.1/\u9o R T st.2.2.1/\u9o R T st.2.2.2.1
theorem k7o_ok {R T ct k r a b o u v} (hc:u9o R T ct) (h:k7o k r a b (n0 o a b) u v ct=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 cases ct with | none=>cases h | some c=>exact v0 (R:=R) hc h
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
theorem ab2x {c rl pq a b z u v m o r} (h:ab2 c rl pq a b z u v m o=some r):∃ st,o=some st/\ab2 c rl pq a b z u v m (some st)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ab4x {c rl s a b z ka kb kR kz pq o r} (h:k7b_1 c rl s a b z ka kb kR kz pq o=some r):∃ st,o=some st/\k7b_1 c rl s a b z ka kb kR kz pq (some st)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ad0nx {R T t k nx r a b o u v hi} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:ab0nx (q1 t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 have ht':=ht rfl;unfold ab0nx q1 at h;dsimp only at h
 cases e2:Nat.blt hi (t.cuts.length+t.kws.length)
 · rw [e2,bcf] at h
   cases hp1:p5 t.perms (Nat.div (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
   | none=>rw [hp1] at h;cases h
   | some l=>cases hn1:aa82 (toC256 nx) (Nat.mod (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
     | none=>rw [hp1,hn1] at h;cases h
     | some sn=>
      rw [hp1,hn1] at h;simp only [ba] at h;obtain ⟨hl,h0⟩:=h
      have ha:∀ x ∈ p1 r a b (n0 o a b) u v,p0 (x4 l x) sn=true:=by cases hel:l.isEmpty<;>rw [hel] at h0;exact ae.mp h0;cases l with | nil=>exact ae.mp h0 | cons=>cases hel
      have sy:=ae.mp ht'.2.1 l (p6 hp1);have l5:∀ j ∈ l,j<5:=by simp only [x6,ba,ae,bl] at sy;exact sy.1
      rw [<-p2];apply x7 l sy
      have nd:(((p1 r a b (n0 o a b) u v).map (x4 l)).map m4).Nodup:=by
       have hg:∀ kr:LN,(kr.map m4).Nodup->((kr.map (x4 l)).map m4).Nodup:=fun kr=>by induction kr with | nil=>exact fun _=>.nil | cons x _ ih=>intro hd;simp only [mp,nc,mm] at hd ⊢;exact ⟨fun ⟨_,⟨y,hy,rfl⟩,he⟩=>hd.1 ⟨y,hy,x5 l l5 he⟩,ih hd.2⟩
       exact hg _ (p2 ..▸nk)
      exact m0 (a0 nd (by simp only [length_map];exact be hl) fun w hw=>by obtain ⟨_,w1,rfl⟩:=mm.mp hw;obtain ⟨x,hx,rfl⟩:=mm.mp w1;obtain ⟨y,hy,he⟩:=an.mp ((p0_eq ..).symm.trans (ha x hx));exact mm.mpr ⟨y,hy,by rw [be he]⟩).symm (hn sn (aa92 hn1))
 · rw [e2,bct] at h;cases h
theorem ab2s_pres {R T t k nx pq a b z u v st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:ab2s (q1 t k nx) pq a b z u v st=some st'):stOk R T st':=by
 rcases st with ⟨ct0,ct1,ct2,ct3,rest⟩;obtain ⟨h0,h1,h2,h3⟩:=hs;unfold ab2s at h;dsimp only at h
 split at h
 · cases h;exact ⟨h0,h1,h2,h3⟩
 · split at h
   · cases h
   · split at h <;> first | (cases h;exact ⟨h1,h0,h2,h3⟩) | cases h
   · split at h <;> first | (cases h;exact ⟨h2,h0,h1,h3⟩) | cases h
   · split at h <;> first | (cases h;exact ⟨h3,h0,h1,h2⟩) | cases h
   · split at h
     · cases hg:aa8 (toC16 t.cuts) (Nat.sub _ 3) with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;dsimp only at h;split at h <;> first | (cases h;exact ⟨(ht rfl).1 ct (aa9 hg),h0,h1,h2⟩) | cases h
     · split at h <;> first | (cases h;exact ⟨h0,h1,h2,h3⟩) | cases h
theorem ab2s_ok {R T t k nx pq a b o u v st st'} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 pq a b (n0 o a b) u v).Nodup) (hs:stOk R T st) (h:ab2s (q1 t k nx) pq a b (n0 o a b) u v st=some st'):k9 (m4 T) k (o9 pq a b (n0 o a b) u v):=by
 rcases st with ⟨ct0,ct1,ct2,ct3,rest⟩;obtain ⟨h0,h1,h2,h3⟩:=hs;unfold ab2s at h;dsimp only at h
 split at h
 · exact k7o_ok h0 ‹_›
 · split at h
   · cases h
   · split at h <;> first | exact k7o_ok h1 ‹_› | cases h
   · split at h <;> first | exact k7o_ok h2 ‹_› | cases h
   · split at h <;> first | exact k7o_ok h3 ‹_› | cases h
   · split at h
     · cases hg:aa8 (toC16 t.cuts) (Nat.sub _ 3) with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;dsimp only at h;split at h <;> first | exact v0 ((ht rfl).1 ct (aa9 hg)) ‹_› | cases h
     · split at h <;> first | exact ad0nx ht hn nk ‹_› | cases h
theorem ab2_pres {R T t k nx rl pq a b z u v m st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:ab2 (q1 t k nx) rl pq a b z u v m (some st)=some st'):stOk R T st':=by
 unfold ab2 at h;dsimp only at h;split at h
 · cases h;exact hs
 · exact ab2s_pres ht hs h
theorem k7b1_pres {R T t k nx rl s a b z ka kb kR kz pq st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:k7b_1 (q1 t k nx) rl s a b z ka kb kR kz pq (some st)=some st'):stOk R T st':=by
 unfold k7b_1 at h;dsimp only at h;split at h
 · cases h;exact hs
 · unfold ab3 at h;obtain ⟨_,g3,c4⟩:=ab2x h;obtain ⟨_,g2,c3⟩:=ab2x g3;obtain ⟨_,g1,c2⟩:=ab2x g2;obtain ⟨_,e1,c1⟩:=ab2x g1;cases e1
   exact ab2_pres ht (ab2_pres ht (ab2_pres ht (ab2_pres ht hs c1) c2) c3) c4
theorem ab4_pres {R T t k nx rl s x y kR p q st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:ab4 (q1 t k nx) rl s x y kR p q st=some st'):stOk R T st':=by
 unfold ab4 at h;obtain ⟨_,g3,r4⟩:=ab4x h;obtain ⟨_,g2,r3⟩:=ab4x g3;obtain ⟨_,g1,r2⟩:=ab4x g2;obtain ⟨_,e1,r1⟩:=ab4x g1;cases e1
 exact k7b1_pres ht (k7b1_pres ht (k7b1_pres ht (k7b1_pres ht hs r1) r2) r3) r4
theorem ad2 {R T t k nx s x y kR o u v p q st ho} (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (ndW:(s.map m4).Nodup) (ho4:o<4) (hpm:(x.1::y.1::(p++q)).Perm s) (hft:(p++q).length+(o8 u+o8 v)<=k) (ha:ac2 t.mts t.xts x) (hb:ac2 t.mts t.xts y) (hkR:ac3 t.mts t.xts kR (p++q)) (hfr:m4 (n0 o x.1 y.1) ∉ s.map m4) (h0:m4 (n0 o x.1 y.1)≠a5) (h1:m4 (n0 o x.1 y.1)≠a6) (hst:stOk R T st) (hpk:ab4 (q1 t k nx) (s.length - 2) s x y kR p q st=some ho):k9 (m4 T) k (o9 (p++q) x.1 y.1 (n0 o x.1 y.1) u v):=by
 rcases x with ⟨a,ua,va,ka⟩;rcases y with ⟨b,ub,vb,kb⟩;dsimp only at*
 have ht':=ht rfl;let z:=n0 o a b;let pq:=p++q;let C:=q1 t k nx;let rl:=s.length - 2
 have ndp:=(hpm.map m4).nodup_iff.mpr ndW;simp only [mp,nc,mc,not_or] at ndp
 have nk:(o9 pq a b z u v).Nodup:=nc.mpr ⟨fun m=>hfr ((hpm.map m4).mem_iff.mp (by rcases h6 m with e | h;exact e▸.head _;rcases h6 h with e | h;exact e▸.tail _ (.head _);exact .tail _ (.tail _ h))),j6 u _ _ (j6 v (m4 b) _ ndp.2.2 ndp.2.1) (by cases v;exact ndp.1.2;simp only [b2,it_,mc,not_or];exact ndp.1)⟩
 have rle:rl=pq.length:=by have:=hpm.length_eq;simp only [lc] at this;dsimp only [rl,pq];omega
 have cbr:∀ {m st' st'' ex},stOk R T st'->ac3 t.mts t.xts m (pq++ex)->((pq++ex).map m4).Perm (o9 pq a b z u v)->ab2 C rl pq a b z u v m (some st')=some st''->k9 (m4 T) k (o9 pq a b z u v):=by
  intro m st' st'' ex hs' hm pm br;unfold ab2 at br
  cases hc:Nat.blt C.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m C.1)
  · simp only [hc,bf,↓reduceIte] at br
    exact ab2s_ok ht hn nk hs' br
  · simp only [bo,bn] at hc;rcases hc with sz | km
    · rw [bl] at sz;simp only [Nat.add_eq] at sz;dsimp only [C,q1,rl,pq] at rle sz;omega
    · exact m0 pm (aa6 ht'.2.2.1 ht'.2.2.2 hm.1 km hm.2)
 have chk:∀ (uz vz:Nat) {st1 st2},stOk R T st1->uz<2^(t.mts.length*t.xts.length)->vz<2^(t.mts.length*t.xts.length)->(∀ i j (_ :i<t.mts.length) (_ :j<t.xts.length),uz.testBit (i*t.xts.length+j)=z.testBit t.mts[i]/\vz.testBit (i*t.xts.length+j)=z.testBit t.xts[j])->k7b_1 C rl s a b z ka kb kR (Nat.xor uz vz) pq (some st1)=some st2->k9 (m4 T) k (o9 pq a b z u v):=by
  intro uz vz st1 st2 hs1 huz hvz hzb h4
  have ns:(Nat.beq z 0||Nat.beq z m5||p0 z s)=false:=by
   cases h:Nat.beq z 0||Nat.beq z m5||p0 z s;rfl
   simp only [bo] at h;rcases h with (e0 | ef) | hs'
   · exact False.elim (h0 (by change m4 z=_;rw [be e0];rfl))
   · exact False.elim (h1 (by change m4 z=_;rw [be ef];exact c6 fun r=>by rw [n1,c3];revert r;decide+kernel))
   · obtain ⟨y,hy,e⟩:=an.mp ((p0_eq ..).symm.trans hs');exact False.elim (hfr (by change m4 z ∈ _;rw [<-be e];exact m3m hy))
  unfold k7b_1 at h4;rw [ns] at h4;simp only [bf,↓reduceIte] at h4
  have kz:ac3 t.mts t.xts (Nat.xor uz vz) [z]:=⟨Nat.xor_lt_two_pow huz hvz,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;obtain ⟨eu,ev⟩:=hzb i j hi hj;rw [n4,eu,ev] at hm;revert hm;cases z.testBit t.mts[i]<;>cases z.testBit t.xts[j]<;>decide⟩
  have ep:∀ u v,((pq++z::b2 u a (b2 v b [])).map m4).Perm (o9 pq a b z u v):=fun u v=>by rw [map_append];refine perm_append_comm.trans ?_;cases u<;>cases v<;>exact .refl _
  obtain ⟨s3,g3,c4⟩:=ab2x h4;obtain ⟨s2,g2,c3⟩:=ab2x g3;obtain ⟨s1,g1,c2⟩:=ab2x g2;obtain ⟨_,e1,c1⟩:=ab2x g1;cases e1
  have hs1':=ab2_pres ht hs1 c1;have hs2':=ab2_pres ht hs1' c2;have hs3':=ab2_pres ht hs2' c3
  cases u<;>cases v
  · exact cbr hs3' (ac4 hkR kz) (ep false false) c4
  · exact cbr hs2' (by have h:=ac4 (ac4 hkR kz) (ac5 hb);rwa [append_assoc] at h) (ep false true) c3
  · exact cbr hs1' (by have h:=ac4 (ac4 hkR kz) (ac5 ha);rwa [append_assoc] at h) (ep true false) c2
  · exact cbr hs1 (by have h:=ac4 (ac4 hkR kz) (ac4 (ac5 ha) (ac5 hb));rwa [append_assoc] at h) (ep true true) c1
 obtain ⟨s3,g3,r4⟩:=ab4x hpk;obtain ⟨s2,g2,r3⟩:=ab4x g3;obtain ⟨s1,g1,r2⟩:=ab4x g2;obtain ⟨_,e1,r1⟩:=ab4x g1;cases e1
 have hr1:=k7b1_pres ht hst r1;have hr2:=k7b1_pres ht hr1 r2;have hr3:=k7b1_pres ht hr2 r3
 have au:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1;have av:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
 have bu:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1;have bv:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
 dsimp only at au av bu bv
 rcases b4 ho4 with rfl | rfl | rfl | rfl
 · exact chk (Nat.land ua ub) (Nat.land va vb) hst (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by change _ =(Nat.land a b).testBit _/\_ =(Nat.land a b).testBit _;simp only [n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r1
 · exact chk (Nat.lor ua ub) (Nat.lor va vb) hr1 (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by change _ =(Nat.lor a b).testBit _/\_ =(Nat.lor a b).testBit _;simp only [n3,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r2
 · exact chk (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb)) hr2 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.2.1) (fun i j hi hj=>by change _ =(Nat.xor a (Nat.land a b)).testBit _/\_ =(Nat.xor a (Nat.land a b)).testBit _;simp only [z3,n4,n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r3
 · exact chk (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va)) hr3 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.2.1) (fun i j hi hj=>by change _ =(Nat.xor b (Nat.land a b)).testBit _/\_ =(Nat.xor b (Nat.land a b)).testBit _;simp only [z3,n4,n2,bu i j hi hj,au i j hi hj,bv i j hi hj,av i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r4
def ac9 (R:LN) (T:Nat) (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,stOk R T h/\(y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
def ac8 (R:LN) (T:Nat) (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,stOk R T h/\(x.1::y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
theorem ab1n (l:L N4):ab1 l≠[]:=by cases l with | nil=>decide | cons _ tl=>unfold ab1;cases ab1 tl<;>exact cons_ne_nil _ _
theorem ad3 {R T t k nx} {rl:Nat} {s P Q:LN} {x:N4} (ht:TabsP true R T t):∀ (ws:L N4) (ww p:LN) (pk:Nat) (st ho:ST),stOk R T st->ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab5 (q1 t k nx) rl s x p ws ww (ab1 ws) pk st=some ho->stOk R T ho/\∀ w ∈ ws,ac9 R T (q1 t k nx) rl s P Q (p++ws.map Prod.fst) x w:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ hst _ _ _ hgo;unfold ab5 at hgo;cases hgo;exact ⟨hst,fun _ hw=>(by cases hw)⟩
 | cons hd tl ih=>
  intro ww p pk st ho hst hw1 hws hkP hgo;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab5 at hgo
   cases st1:ab1 tl with | nil=>exact False.elim (ab1n tl st1) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st1]] at hgo;dsimp only at hgo
    cases pe:ab4 (q1 t k nx) rl s x hd (Nat.lor pk sf) p q st with | none=>rw [pe] at hgo;cases hgo | some st'=>
     rw [pe] at hgo;dsimp only at hgo
     have hst':=ab4_pres ht hst pe
     obtain ⟨hho,ihw⟩:=ih q (hd.1::p) (Nat.lor pk hd.2.2.2) st' ho hst' hq htl (ac6 (hws hd (.head _)) hkP) (st1▸hgo)
     refine ⟨hho,fun w hw=>?_⟩
     rcases mc.mp hw with rfl | hw
     · exact ⟨p,q,Nat.lor pk sf,st,st',hst,by rw [hq,mp];exact perm_middle.symm,by rw [hq];exact ac4 hkP (by simpa only [st1,headD_cons] using ac7 P Q tl htl),pe⟩
     · obtain ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩:=ihw w hw
       exact ⟨a,b,k',h1,h2,hh1,p'.trans (by rw [mp];exact perm_middle.symm),k'',e'⟩
theorem ad4 {R T t k nx} {rl:Nat} {s P Q:LN} (ht:TabsP true R T t):∀ (ws:L N4) (ww p:LN) (pk:Nat) (st ho:ST),stOk R T st->ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab6 (q1 t k nx) rl s p ws ww (ab1 ws) pk st=some ho->∀ x ∈ ws,∀ y ∈ ws,x.1≠y.1->ac8 R T (q1 t k nx) rl s P Q (p++ws.map Prod.fst) x y\/ac8 R T (q1 t k nx) rl s P Q (p++ws.map Prod.fst) y x:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ _ hx;cases hx
 | cons hd tl ih=>
  intro ww p pk st ho hst hw1 hws hkP hgo x hx y hy e;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab6 at hgo
   cases st1:ab1 tl with | nil=>exact False.elim (ab1n tl st1) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st1]] at hgo;dsimp only at hgo
    cases bk0:ab5 (q1 t k nx) rl s hd p tl q (sf::sfs) pk st with | none=>rw [bk0] at hgo;cases hgo | some st'=>
     rw [bk0] at hgo;dsimp only at hgo;have bk:ab5 (q1 t k nx) rl s hd p tl q (ab1 tl) pk st=some st':=st1▸bk0
     obtain ⟨hst',hbk⟩:=ad3 ht tl q p pk st st' hst hq htl hkP bk
     have hm:((hd.1::p)++tl.map Prod.fst).Perm (p++(hd::tl).map Prod.fst):=by rw [mp];exact perm_middle.symm
     rcases mc.mp hx with rfl | hx'<;>rcases mc.mp hy with rfl | hy'
     · exact absurd rfl e
     · obtain ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩:=hbk y hy';exact .inl ⟨a,b,k',h1,h2,hh1,(Perm.cons x.1 p').trans hm,k'',e'⟩
     · obtain ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩:=hbk x hx';exact .inr ⟨a,b,k',h1,h2,hh1,(Perm.cons y.1 p').trans hm,k'',e'⟩
     · exact (ih q (hd.1::p) (Nat.lor pk hd.2.2.2) st' ho hst' hq htl (ac6 (hws hd (.head _)) hkP) (st1▸hgo) x hx' y hy' e).imp (fun ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩=>⟨a,b,k',h1,h2,hh1,p'.trans hm,k'',e'⟩) (fun ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩=>⟨a,b,k',h1,h2,hh1,p'.trans hm,k'',e'⟩)
theorem b2p {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 u a (b2 v b r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact .cons _ (.cons _ h)
theorem b2s {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 v b (b2 u a r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact (Perm.swap _ _ _).trans (.cons _ (.cons _ h))
theorem ad5 {R T E t k nx i0 i1 i2 i3 s hs ho} (hB:baseOK T R E=true) (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (hi0:u9o R T i0) (hi1:u9o R T i1) (hi2:u9o R T i2) (hi3:u9o R T i3) (h:ab8 (q1 t k nx) i0 i1 i2 i3 T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) s hs=some ho):k9 (m4 T) (k+1) (s.map m4):=by
 have b:=o3 hB;unfold ab8 at h;dsimp only at h
 cases pr:p7 s&& !(p0 T s)
 · simp only [pr,bnf,↓reduceIte] at h;cases h
 · simp only [pr,bnt,bf,↓reduceIte] at h;simp only [ba,bn] at pr
   obtain ⟨pw,lt⟩:=p8 pr.1;have ndW:(s.map m4).Nodup:=a2 (pw.imp Nat.ne_of_lt) fun x hx y hy=>o0 (lt x hx) (lt y hy)
   have Tm:m4 T ∉ s.map m4:=fun m=>by obtain ⟨x,hx,e⟩:=mm.mp m;have xt:=o0 (lt x hx) b.1 e;subst xt;have:p0 x s=true:=(p0_eq ..).trans (an.mpr ⟨x,hx,Nat.beq_refl x⟩);rw [pr.2] at this;cases this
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
    have go:∀ {x1 x2:N4} {d' u' v' pW bW kR h1 h2},d'<4->x1 ∈ wi->x2 ∈ wi->m4 (n0 d' x1.1 x2.1)=a8 d (m4 a) (m4 c)->(b2 u' (m4 x1.1) (b2 v' (m4 x2.1) ((pW++bW).map m4))).Perm (b2 u (m4 a) (b2 v (m4 c) r'))->(x1.1::x2.1::(pW++bW)).Perm s->r'.Perm ((pW++bW).map m4)->o8 u'+o8 v'=o8 u+o8 v->ac3 t.mts t.xts kR (pW++bW)->stOk R T h1->ab4 (q1 t k nx) (s.length - 2) s x1 x2 kR pW bW h1=some h2->False:=fun {x1 x2 d' u' v' pW bW kR h1 h2} hd' hx1 hx2 hW hbp hpm hrp hj hkR hh1 hpk=>by
     have ft:(pW++bW).length+(o8 u'+o8 v')<=k:=by have l1:=hrp.length_eq;rw [length_map] at l1;cases u<;>cases v<;>simp only [b2,o8,bf,bct,bcf,it_,if_,lc,l1] at hl hj ⊢<;>omega
     exact m0 (by unfold o9;rw [hW];exact .cons _ hbp) (ad2 ht hn ndW hd' hpm ft (hwi x1 hx1) (hwi x2 hx2) hkR (hW▸fr) (hW▸hpr.1) (hW▸hpr.2) hh1 hpk) k' (by omega) tl
    have ⟨ho',h6⟩:∃ ho',ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (i0,i1,i2,i3,hs)=some ho':=by cases h6:ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (i0,i1,i2,i3,hs) with | none=>rw [h6] at h;cases h | some r=>exact ⟨r,rfl⟩
    rcases ad4 ht (k:=k) (nx:=nx) (rl:=s.length - 2) wi s [] 0 (i0,i1,i2,i3,hs) ho' ⟨hi0,hi1,hi2,hi3⟩ fst.symm hwi ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩ h6 xa hxa xc hxc (by rw [ea,ec];exact ac) with ⟨pW,bW,kR,h1,h2,hh1,hpm,hkR,hpk⟩ | ⟨pW,bW,kR,h1,h2,hh1,hpm,hkR,hpk⟩
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (ea▸ec▸hpm.map m4).symm))
      exact go (u':=u) (v':=v) hd hxa hxc (by rw [ea,ec,n7]) (by rw [ea,ec];exact b2p rp.symm) hpm rp rfl hkR hh1 hpk
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (((Perm.swap _ _ _).trans (ea▸ec▸hpm)).map m4).symm))
      exact go (d':=b1 d) (u':=v) (v':=u) (by rcases b4 hd with rfl | rfl | rfl | rfl<;>decide) hxc hxa (by rw [ea,ec,n7];exact (b5 hd _ _).symm) (by rw [ea,ec];exact b2s rp.symm) hpm rp (Nat.add_comm ..) hkR hh1 hpk
def ad7 (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN):B:=
 Nat.beq n0 t.cuts.length&&Nat.beq n1 (Nat.add t.cuts.length t.kws.length)&&Nat.beq M t.mts.length&&Nat.beq N t.xts.length&&Nat.beq pn (Nat.pow 2 t.xts.length)&&Nat.beq bm (Nat.sub (Nat.pow 2 t.xts.length) 1)&&Nat.beq rm (z7 t.xts.length t.mts.length)&&Nat.beq am (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)&&(P==t.mts.map (Nat.pow 2))&&(Q==t.xts.map (Nat.pow 2))
def DagCfg (u:B) (R:LN) (T:Nat) (E:L N3) (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (ks:L (L y4)):Prop:=
 baseOK T R E=true/\TabsP u R T t/\n0=t.cuts.length/\n1=t.cuts.length+t.kws.length/\M=t.mts.length/\N=t.xts.length/\pn=Nat.pow 2 t.xts.length/\bm=Nat.sub (Nat.pow 2 t.xts.length) 1/\rm=z7 t.xts.length t.mts.length/\am=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1/\P=t.mts.map (Nat.pow 2)/\Q=t.xts.map (Nat.pow 2)/\cs=toC16 t.cuts/\ks=toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 bm M N pn rm am P Q} (hB:baseOK T R E=true) (ht:TabsP u R T t) (hc:ad7 t n0 n1 bm M N pn rm am P Q=true):DagCfg u R T E t n0 n1 bm M N pn rm am P Q (toC16 t.cuts) (toC16 (t.kws.map mkKwM)):=by
 simp only [ad7,ba,bq] at hc;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpn⟩,hbm⟩,hrm⟩,ham⟩,hP⟩,hQ⟩:=hc
 exact ⟨hB,ht,be h0,be h1,be hM,be hN,be hpn,be hbm,be hrm,be ham,hP,hQ,rfl,rfl⟩
theorem aa8_u9o {R T} {cs:L u0} (hc:∀ c ∈ cs,u9 R T c) (i:Nat):u9o R T (aa8 (toC16 cs) i):=by
 cases h:aa8 (toC16 cs) i with | none=>trivial | some ct=>exact hc ct (aa9 h)
theorem levelStep_fast {u R T E t k nt Wp n0 n1 nl bm M N pn rm am P Q cs ks nx} (hs:LN) (hC:DagCfg u R T E t n0 n1 bm M N pn rm am P Q cs ks) (hI:LevelN u T k nt) (hnl:nl=nt.length) (hnx:nx=toC256 nt) (h:ab9 u T k n0 n1 nl bm pn rm am P Q cs ks t.perms nx Wp hs=true):LevelN u T (k+1) Wp:=fun hu=>by
 subst hu;obtain ⟨hB,ht,e0,e1,_,_,epn,ebm,erm,eam,eP,eQ,ecs,eks⟩:=hC
 subst e0 e1 epn ebm erm eam eP eQ ecs eks hnl hnx;unfold ab9 k7b_0 at h;rw [bta] at h;dsimp only at h
 have hi:∀ i,u9o R T (aa8 (toC16 t.cuts) i):=aa8_u9o (ht rfl).1
 have lp:∀ (Ws:L LN) hs,k7b_0l (q1 t k nt) (aa8 (toC16 t.cuts) 0) (aa8 (toC16 t.cuts) 1) (aa8 (toC16 t.cuts) 2) (aa8 (toC16 t.cuts) 3) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) Ws hs=true->∀ st ∈ Ws,k9 (m4 T) (k+1) (st.map m4):=fun Ws=>by
  induction Ws with
  | nil=>intro _ _ _ h;cases h
  | cons s _ ih=>intro hs hl st hst;unfold k7b_0l at hl;cases h1:ab8 (q1 t k nt) _ _ _ _ T _ _ _ _ _ s hs with | none=>rw [h1] at hl;cases hl | some hs'=>rw [h1] at hl;exact (mc.mp hst).elim (·▸ad5 hB ht (hI rfl) (hi 0) (hi 1) (hi 2) (hi 3) h1) (ih hs' hl st)
 exact lp Wp hs h
def ad8 (cs:L LN) (i:Nat):Nat:=match aa8 cs i with | some v=>v | none=>0
def ae0 (v:Nat):Nat->LN->LN | 0,a=>a | n+1,a=>ae0 v n (v::a)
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
def rf (s:BS):BS:=if 30≤s.2.1 then s else match s.2.2 with | []=>s | w::ws=>(s.1+(w<<<s.2.1),s.2.1+512,ws)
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
abbrev LA:=@LevelN_append
set_option maxRecDepth 20000 in
def g_bank:List (List Nat):=[[0xffffaaaaffffaaaa,0xeeeeeeeeeeeeeeee,0xcc00cc00cc00cc00,0x5500550055005500,0x5555000055550000,0x2222222222222222,0xfcf0fcf0fcf0fcf0,0x5555555555005500,0xfffffffff0f0f0f0,0x4444444444444444,0xdd00dd00dd00dd00,0x3333333300000000,0x3300330033003300,0x33ff33ff00000000,0xfcfcfcfcfcfcfcfc,0xff00aa00ff00aa00],[0x5555555500000000,0xffffffffff00ff00,0xcccc8888cccc8888,0xaaffaaff00000000,0xeeaaeeaaeeaaeeaa,0xffffffff55005500,0xfafafafafafafafa,0x30f030f030f030f0,0xfc00fc00fc00fc00,0xff00cc00ff00cc00,0xffffccccffffcccc,0xee00ee00ee00ee00,0xf0f0f0f00000000,0x555500005500,0xff000000ff00,0x88cc88cc88cc88cc],[0x8888888888888888,0xffffffffcc00cc00,0xf0f00000f0f00000,0xaaeeaaeeaaeeaaee,0x1111111111001100,0xfff0fff0fff0fff0,0xaa00aa00aa00aa00,0xcccc0000cccc,0x3333222233332222,0xeeeeaaaaeeeeaaaa,0xcc00cc00cc00cc,0xcccccccc00000000,0xfcfc0000fcfc,0x3030303030303030,0xcc00cc00ff00ff00,0xff000000ff000000],[0x22ee22ee22ee22ee,0xfcfcfcfcf0f0f0f0,0xffffaaaa00000000,0xffffaa00ffffaa00,0xff00ff00000000,0xffff2222ffff2222,0x5555555550505050,0xf0f00000f0f0000,0xffff8888ffff8888,0x5050505050505050,0xc0c0c0c0c0c0c0c,0xf000f000f000f0,0xf0f0f0f0,0xffaaffaaffaaffaa,0xfc00fc00fc00fc,0xeeeeeeeeaaaaaaaa],[0xf0f00000f0f0,0xffffaaaaff00aa00,0xffff000000000000,0x3333333333003300,0xf0f0f0f0f0f0,0xf0f0a0a0f0f0a0a,0xaaaaaaaa00000000,0xfffffafaf0f0f0f0,0xff00ff00,0xddccddccddccddcc,0x550000005500,0xffffffffcccccccc,0xaaaa0000aaaa,0x5454545454545454,0xffff0000,0xffffffffdd00dd00],[0xf000f000f000f000,0xf5f0f5f0f5f0f5f0,0xfcfc0000fcfc0000,0xf000f000f000f00,0x3333000033330000,0xfffff0f0fffff0f0,0xaeaeaeaeaeaeaeae,0xcccccccccc00cc00,0xffffffffaaaaaaaa,0xbbbbbbbbaaaaaaaa,0x5550555055505550,0xfafafafaf0f0f0f0,0xffffaaaa,0x22aa22aa22aa22aa,0xdddd8888dddd8888,0x4444444444004400],[0xddddddddddccddcc,0xff33ff33ff00ff00,0xee00ee00ee00ee,0x5555444455554444,0xf0f0f0f000000000,0xffccffccffccffcc,0xfffff0f0f0f0f0f0,0xf0f0a0a0f0f0a0a0,0x4400440044004400,0x5555000055000000,0xff00ff0000000000,0xcccc0000cccc0000,0xeeeeeeee00000000,0xaaaaaaaaffffaaaa,0xfefefefef0f0f0f0,0xeeeeeeeee0e0e0e0],[0xfcf00000fcf00000,0xaaaafafaaaaafafa,0xffaaaaaaffaaaaaa,0x1100110011001100,0xc0c0c0c0c0c0c0c0,0x5450545054505450,0xaaaafefeaaaafefe,0xddddccccddddcccc,0x3333333322222222,0x7700770077007700,0xffff00000000,0xa0a0a0a0a0a0a0a,0x7733773355005500,0xdd00cc00dd00cc00,0x3232323232323232,0xafafaaaaafafaaaa],[0xfcfca8a8fcfca8a8,0xffffaaeeffffaaee,0xfffffffff000f000,0x3333333330303030,0xff00cc00ff00cc,0xaaaaeeeeaaaaeeee,0x5555550055555500,0xffffaaaaffff0000,0xffff000055000000,0xfffffafafffffafa,0xddddddddcccccccc,0xa0f0a0f0a0f0a0f0,0xbbaabbaabbaabbaa,0x5555555544444444,0xccccccccffffcccc,0xdcdcdcdcdcdcdcdc],[0xffff0a0affff0a0a,0xffffff00ffffff00,0xffffaaaaffaaaaaa,0xeeeeeeeeee00ee00,0xdddddddddd00dd00,0x8888888888cc88cc,0xe0e0e0e0e0e0e0e,0xffffcc00ffffcc00,0xff000000ff0000,0xcccccccc,0xfcf0a8a0fcf0a8a0,0x444400004444,0xaaffaaffaaaaaaaa,0xfcf00000fcf0,0xfafaaaaafafaaaaa,0xeeeeeeeecccccccc],[0x5050f0f0f0f0,0x33ff33ff30f030f0,0xfefefefefefefefe,0xff00aa00ff00aa,0xfff0aaa0fff0aaa0,0xccccccccfcfcfcfc,0xa8fca8fca8fca8fc,0x22ff22ff00000000,0xcececececececece,0xdc00dc00dc00dc00,0xfefeaaaafefeaaaa,0xfff0fff00000000,0xffffeeeeffffeeee,0xffff0f0f00000000,0x3333333311001100,0xffffffffffff0000],[0x1111000011110000,0xffff0000ff000000,0xffff5500ffff5500,0x3ff03ff00000000,0x77ff77ff55005500,0xfefaaaaafefaaaaa,0xccccccccc0c0c0c0,0x555000005550,0xff33aa22ff33aa22,0xf5f5f5f5f0f0f0f0,0xffffffffc0c0c0c0,0x545400005454,0xffff00ccffff00cc,0xeaeaeaeaeaeaeaea,0xcceecceecceeccee,0x8888cccc8888cccc],[0xff11aa00ff11aa00,0xcc00dd00cc00dd00,0xdd55dd55cc00cc00,0x1111111100000000,0xaafaaafaaafaaafa,0xaaffaaffa0f0a0f0,0xeeee0000eeee0000,0xe0e0e0e0e0e0e0e0,0xffffffff0000f0f0,0xccccfcfcccccfcfc,0xbb00bb00bb00bb00,0xaaaaaaaaeeeeeeee,0x2222666622226666,0xbbffbbffaaaaaaaa,0xcccc8888ffffaaaa,0xcccccc00cccccc00],[0x3f3f3f3f00000000,0x30303030f0f0f0f0,0xbabababababababa,0x5555555544004400,0xffffaaaaaaaaaaaa,0xfff00000fff00000,0xaa00aa00aa00aa,0xffeeffeeffeeffee,0xcc44cc00cc44cc,0xf4f0f4f0f4f0f4f0,0xaafeaafeaafeaafe,0xaa00ff00aa00ff00,0x505000005050,0xf0f0f0f0f000f00,0xff005500ff005500,0xfcccfcccfcccfccc],[0xffccccccffcccccc,0xfcfcccccfcfccccc,0xff003300ff003300,0xaaaa0000aaaa0000,0xdd11dd11dd00dd00,0xdc50dc50dc50dc50,0xf5f00000f5f00000,0xcc00cc00dd00dd00,0xbafabafabafabafa,0xffffaaaaf0f0a0a0,0xff00ee00ff00ee00,0xfa00fa00fa00fa00,0xcc44cc44cc44cc44,0xf3f0f3f0f3f0f3f0,0xa8a8a8a8a8a8a8a8,0x33ee33ee33ee33ee],[0xcc008800cc008800,0xdd110000dd110000,0xfefefefe00000000,0x1111111110101010,0xffffffff11001100,0xcccceeeecccceeee,0x1010101010101010,0xffffffffeeeeeeee,0xeeeeeeee,0xf0f0f000f0f0f00,0xf0f0fff0f0f0fff0,0xf0f0fffff0f0f0f0,0xfff0fff0f0f0f0f0,0xf0f0f0f0fff0fff0,0xf0fff0fff0f0f0f0,0xdddd0000dddd0000],[0xffffa0a0ffffa0a0,0x5f5f00005f5f0000,0x55ff000055ff0000,0xf0f0c0c0f0f0c0c,0x5400540054005400,0x5555555555550000,0xeeee0000eeee,0xa0a0a0a0a0a0a0a0,0x32fe32fe30f030f0,0xff008800ff008800,0xffffffffe0e0e0e0,0x1f1f1f1f00000000,0xfefefefe,0x10101010f0f0f0f0,0x33ff22aa33ff22aa,0xeeeeaaeeeeeeaaee],[0xfffaaaaafffaaaaa,0xffff0000dd000000,0xffff22aaffff22aa,0xaaaaffaaaaaaffaa,0xaaaaaaaaffaaffaa,0x3333330033333300,0xfcfcf8f8fcfcf8f8,0xccccdcdcccccdcdc,0xccffccffcccccccc,0xfff00000fff0,0xffff0000ff00,0xfdf0fdf0fdf0fdf0,0xf500f500f500f500,0xcfcfcccccfcfcccc,0xffffcccccccccccc,0xaaaaaaaafafafafa],[0xfc00cc00fc00cc00,0xeeeeeeeeeeaaeeaa,0xc8c8c8c8c8c8c8c8,0xf4f4f4f4f4f4f4f4,0xf3f3f3f3f0f0f0f0,0x33ff32fa30f030f0,0x3300770033007700,0x5511000055110000,0x5f0f55005f0f5500,0xccffccffc0f0c0f0,0xffffeeee00000000,0xffffaaaacccc8888,0xccccccccffffeeee,0x1111444411114444,0x6666666666666666,0x3322332233223322],[0x7530753075307530,0xfe00fe00fe00fe00,0xccc0ccc0ccc0ccc0,0xeee0eee0eee0eee0,0xf0fcf0fcf0fcf0fc,0x3330333033303330,0xccfcccfcccfcccfc,0xfff0faf0fff0faf0,0xfffffffffc00fc00,0x5544554455445544,0xaaffaaaaaaffaaaa,0xdddddddddcdcdcdc,0xf5f50000f5f50000,0xffff88ccffff88cc,0xcccc4444cccc4444,0xcccccccc88888888],[0xbbbbaaaabbbbaaaa,0x500050005000500,0xaa00aa00ff00ff00,0xffff3300ffff3300,0xaaaaaaaa,0xdddd8888ddcc88cc,0xeeeeeeee44004400,0xdd55dd55dd00dd00,0xffff550055005500,0xeeeeeeeeffffeeee,0xeeeeeeee0000eeee,0xcccc8888ccff88aa,0xdddcdddcdddcdddc,0xddddddddd0d0d0d0,0xeeffeeff44004400,0xff333333ff000000],[0xfdf0fcf0fdf0fcf0,0xffff5555ffff5500,0x7777777777007700,0xcc88cc88cc88cc88,0xee22ee22ee22ee22,0xaaffaaff88cc88cc,0x55005500ffff5500,0xccffccccccffcccc,0xeeffeeff00000000,0xcccc8c8ccccc8c8c,0xcc00cc00cccccccc,0xff00aa00ffffaaaa,0xff22ff22ff22ff22,0xccc0ccc0ccc0ccc,0xcccccc00cccccc,0xcccc0c0ccccc0c0c],[0xcccccccc0c0c0c0c,0xcccccccc0000cccc,0xecececececececec,0x32fa32fa32fa32fa,0x44cc44cc44cc44cc,0xeeeecccceeeecccc,0xcc00cc00ff00cc00,0x3c3c3c3c3c3c3c3c,0x33cc33cc33cc33cc,0x5454545450505050,0xcc00cc00fc00fc00,0xfcfcfcfcfcf0fcf0,0xa8a8fcfca8a8fcfc,0xaa22aa22aa22aa22,0xffff4444ffff4444,0x88888888cccccccc],[0xfaaafaaafaaafaaa,0xcccccccceeeeeeee,0xff330000ff330000,0xfefe0000fefe0000,0xff0faa0aff0faa0a,0xf0f0a0a0ffffaaaa,0xee44ee00ee44ee,0xffbbaaaaffbbaaaa,0xf0f0f0f0d000d00,0x5450000054500000,0xbbbbbbbbbbaabbaa,0xdddd0000ddcc,0xbbbbbbbb00000000,0xffff8888ffff88cc,0xf0a0f0a0f0a0f0a,0xf5f00000f5f0],[0xff55ff00ff55ff00,0xf5f05500f5f05500,0xeeeeee00eeeeee00,0xafaaafaaafaaafaa,0xeeeeeeaaeeeeeeaa,0xffffffff00005500,0xeeeeeeeeeeeeaaaa,0x1111110011111100,0xff00af00ff00af00,0x5550000055500000,0x20f020f020f020f0,0x555500000000,0xddd0ddd0ddd0ddd0,0xfafa0000fafa,0xfefafefafefafefa,0xdcdc0000dcdc],[0xffff00aaffff00aa,0xeeffeeffcccccccc,0xfcfcfcfccccccccc,0xcc00cc00ffffcc00,0xeeeeeeeeeaeaeaea,0xf000ff00f000ff00,0x3333cccc3333cccc,0x8c8c8c8c8c8c8c8c,0xcf00cf00cf00cf00,0xcc00ff00cc00ff00,0xff00ff00cc00cc00,0xff000f00ff000f00,0xff00ff00f000f000,0xff000000ff00ff00,0xf0f0fcfcf0f0fcfc,0x3333333333330000],[0x300030003000300,0xf300f300f300f300,0xdd11cc00dd11cc00,0x22ee66ee22ee66ee,0xff11ff11ff00ff00,0xcc00fcf0fcf0fcf0,0xcc44cc00cc44cc00,0x55dd00cc55dd00cc,0xffff22eeffff22ee,0x32fe32fe32fe32fe,0xccf0ccf0ccf0ccf0,0xccff88aaccff88aa,0x3333777700000000,0xfefefafaf0f0f0f0,0xffff5555ff005500,0xfdf00000fdf00000],[0xdd000000dd00,0x4444444400004444,0x2222f2f22222f2f2,0xf0f0f5f5f0f0f0f0,0xdd00dd00dc00dc00,0xff33bb33ff00aa00,0x5555050500000000,0xffffaaee00000000,0xccccddddccccddcc,0x7777000077770000,0x7770777077707770,0xcccc88cccccc88cc,0xff00ee00ff00ee,0xffffeeee,0xeeeefefeeeeefefe,0xcc00cccccc00cccc],[0xfef0fef0fef0fef0,0xcc0ccc0ccc0ccc0c,0xffffafaf00000000,0xffffaaaa0f0f0a0a,0xf0f0f5f0f0f0f5f0,0xffffaaff00000000,0xf0f0f0f0fffffafa,0xff00aa00ff00ff00,0x888c888c888c888c,0xdcccdcccdcccdccc,0xff00bb00ff00bb00,0x888888888c8c8c8c,0x5f5f5f5f00000000,0xc4c4c4c4c4c4c4c4,0x5555dddd0000cccc,0xee00ee00cc00cc00],[0x5500440055004400,0xaa00aa00af00af00,0x2222222233332222,0xdd00cc00dd00cc,0xfafefafefafefafe,0xa0e0a0e0a0e0a0e,0xeeeaeeeaeeeaeeea,0xeeeeeeeeaaeeaaee,0x55550000ffff0000,0xffffa8a8ffffa8a8,0xcf0fcc00cf0fcc00,0x4400440055005500,0x2222aaaa2222aaaa,0xaaaaaaaaaa00aa00,0x1110111011101110,0xf0f0f0f0f0f0000],[0xaf00af00af00af00,0xffffffaaffffffaa,0xffffffffffffaaaa,0x3300ff003300ff00,0x33003300ff00ff00,0xf000f00ff00ff00,0xf000f000ff00ff00,0xff00ff00ff00,0xeecceecceecceecc,0xfaf0faf0faf0faf0,0xfafafafaaaaaaaaa,0xcccccccccccc0000,0xccccccccffccffcc,0xcc000000cc00,0x330000003300,0xffff3333ffff0000],[0xffff0000ffffaaaa,0xff550000ff550000,0xaaa0aaa0aaa0aaa0,0x77ff000055000000,0x33ff33ff20e020e0,0xff33ff77ff00ff00,0xcc00dd55cc00dd00,0xdcdc8888dcdc8888,0xa8f0a8f0a8f0a8f0,0xdc10dc10dc10dc10,0x33ff33ff22ee22ee,0xdd11dd11cc00cc00,0xfe00fe00fe00fe,0x3330777033307770,0x3333777730307070,0x3333777733007700],[0xccff88ffcccc8888,0xcccf888acccf888a,0xcccc8888cfcf8a8a,0xccff88aacccc8888,0xdddd8888dd008800,0xdddd88ccdddd88cc,0xbbffbbff11001100,0xffffaaaa55000000,0xfc54fc00fc54fc,0xff55ff00005500,0xcc00ee00cc00ee00,0x9999999999cc99cc,0xcccc8888cccc88cc,0x3333220033332200,0xccccc8c8ccccc8c8,0xcccccc88cccccc88],[0xcccccccccccc8888,0xeeee00eeeeee00ee,0xcfcf8a8acfcf8a8a,0x3300220033002200,0xf0f0f4f4f0f0f4f4,0xeeeeaaaa00000000,0x1111555500000000,0xee00ee00ff00ff00,0x3333323233333232,0xeeeeaeaeeeeeaeae,0xff00ff50ff00ff50,0xffffffff00005050,0xf0f0a0affffaaaa,0xf0f0f0a0f0f0f0a,0xccccddccccccddcc,0xf0f0f0f0f0f0a0a],[0xff00ff55ff00ff00,0xaaa0fff0aaa0fff0,0xaaaaffffaa00ff00,0x5555440055554400,0xaaaafffaaaaafffa,0x5050555050505550,0xaaaaffffaaaaffaa,0x88888888cccc8888,0xddccccccddcccccc,0xffcceeccffcceecc,0x3130313031303130,0xfafffafff0f0f0f0,0xffff00005500,0x55005500f5f0f5f0,0xdd00dd00cc00cc00,0xfc30fc30fc30fc30],[0xae00ae00ae00ae,0x5151515150505050,0xaa00aa00ff00aa00,0x33332222ffffaaaa,0xdd55cc00dd55cc00,0xddddcccc55550000,0xeaeaeeeeeaeaeeee,0xaaeeeeeeaaeeeeee,0xeeeeeeeeaaaaeeee,0xf555f555f000f000,0x545000005450,0xcc00cc00fcf0fcf0,0x33333333cccccccc,0xeaeeeaeeeaeeeaee,0x4444444440404040,0x5500550050005000],[0xfc00fc00f000f000,0x33ff33ff22aa22aa,0x5700570057005700,0xdd550000dd550000,0xcc000000ffff0000,0xf3fff3fff0f0f0f0,0xfcf0cc00fcf0cc00,0xffffccccff00cc00,0x1100110055005500,0xffaaeeaaffaaeeaa,0xff33ff00000000,0xfffffcfcf0f0f0f0,0xffaabbaaffaabbaa,0x4440444044404440,0x7744774477447744,0x3f003f003f003f00],[0x88aa88aa88aa88aa,0xf00ff000f00ff00,0xff00ff000f000f00,0xff00ff000000ff00,0xf2f2f2f2f2f2f2f2,0x404040404040404,0xffffffff55550000,0xffffffffa0a0a0a0,0xcd00cd00cd00cd00,0x5000500050005000,0x5500000055000000,0xaaff0000aaff0000,0xff00ff00aa00aa00,0x1100550011005500,0xc0c0ccccc0c0cccc,0xff00ff00ff000000],[0xaaaaffffaaaaaaaa,0xc000c000c000c00,0xf0f0f0f0fcfcfcfc,0xcccccccc00cc00cc,0xffffccccffff0000,0x50505050f0f0f0f0,0xffff000055550000,0xffff0c0cffff0c0c,0x33ff000033ff0000,0xffffffff33003300,0xccffccff00000000,0xee00aa00ee00aa00,0xaaaa8888aaaa8888,0xffffcccc00000000,0xffcc0000ffcc0000,0x66ee66ee44004400],[0xcc00dc50fcf0fcf0,0xfff08880fff08880,0xffff8888ff008800,0x7070f0f0f0f0,0xcdcd8888cdcd8888,0xdcdcd8d8dcdcd8d8,0xeeeeeeeecc00cc00,0xffee5500ffee5500,0xcccc8888dddd8888,0xdddd8888cccc8888,0xddddddddcccc8888,0xdd118800dd118800,0xffeeaaaaffeeaaaa,0x1f1f0a0a1f1f0a0a,0x11110000ffffaaaa,0xccfc88f8ccfc88f8],[0x222e222e222e222e,0xccc08880ccc08880,0x3330222033302220,0xccfc88a8ccfc88a8,0x222222222e2e2e2e,0x2222222222ee22ee,0xcccc8888cc008800,0x3333222233002200,0xccccc8c8c0c0c0c0,0xbbeebbeebbeebbee,0x4450445044504450,0xccc88888ccc88888,0xcccc8888cc888888,0xfffff0f0fdf0f0f0,0xf0f020f0f0f0,0xddddd8d8ddddd8d8],[0x2222727222227272,0x2222772222227722,0xddddd8d8d0d0d0d0,0x22fe22fe22fe22fe,0xf4f00000f4f00000,0x7733000055000000,0x773300005500,0x88cc88cca8fca8fc,0x88cc88ccaaff88cc,0x1155115510501050,0xdd55dd55dc50dc50,0xff337733ff005500,0xffbbbbbbffaaaaaa,0x1155115511001100,0x3333111133331100,0xfafa0000f0f0],[0xffffaaaf00000000,0xb0b0b0b0b0f0b0f0,0xdddd0000ddcc0000,0xff008800ffff8888,0xeeee8888eeee8888,0xf0f08080f0f0808,0xffff8888,0xcccc8888ffff8888,0xf0f08080f0f08080,0xffff888800000000,0x7474747474747474,0xb8b8b8b8b8b8b8b8,0x8888f8f88888f8f8,0x7777777770707070,0x88ff88ff88888888,0x44ee44ee44ee44ee],[0xeeeeaa00eeeeaa00,0xcccc8800cccc8800,0xf0f0a000f0f0a00,0xffffaa00,0xaf0faa00af0faa00,0xaa00aa00ffffaa00,0xeeee4400eeee4400,0xeeeeee00eeeeee,0xeeeeeeeeeeee0000,0xeeeeeeee00004444,0x2222eeee2222eeee,0xeeee2222eeee2222,0xf0faaaa0f0faaaa,0xaaaaffffaaaa,0x1111111111110000,0x2e2e2e2e2e2e2e2e],[0xe2e2e2e2e2e2e2e2,0x3030707030307070,0xffffffffcccc8888,0x22222222eeeeeeee,0xeeeeeeee22222222,0xf0fef0fef0fef0fe,0xe0eee0eee0eee0ee,0x3333332233333322,0xccffcceeccffccee,0xcc00cc44cc00cc44,0xeeeeeeee00ee00ee,0x3333333333332222,0xccccddddcccccccc,0xcccc8888cccccccc,0xeeeeaaaaeeeeeeee,0xeeee4444eeee4444],[0xfff05550fff05550,0xa8a0a8a0a8a0a8a0,0x5555004455550044,0xffff88aaffff88aa,0xffffee00ffffee00,0xee000000ee00,0x11ee11ee11ee11ee,0x8c8c88888c8c8888,0xee00ee00ff00ee00,0x22ff22ff20f020f0,0xdd00dd00ffffdd00,0xfdf00000fdf0,0xffff0000dd00,0xf2fff2fff0f0f0f0,0x22222222ffff2222,0xdddddd00dddddd00],[0xdddddddddddd0000,0xcccccccc00004444,0x22ff22ff22222222,0xff44ff00004444,0xbbbbbbbbb0b0b0b0,0xbbbbbbbbbb00bb00,0x44444444ffff4444,0xcccc0808ffff0a0a,0xffffffffdc00dc00,0xdc00dc00dc00dc,0xdcdcdcdc50505050,0xcccc8800ffffaa00,0x54f054f054f054f0,0x54fc54fc50f050f0,0xb0f0b0f0b0f0b0f0,0xbbffbbff00000000],[0xf1f0f1f0f1f0f1f0,0xf8fcf8fcf8fcf8fc,0xecfcecfcecfcecfc,0x7733000077330000,0x8ccc8ccc8ccc8ccc,0xa5f0a5f0a5f0a5f0,0x88cccccc88cccccc,0xf5f0f0f0f5f0f0f0,0xa0f0f0f0a0f0f0f0,0x55000000ffff0000,0x3333773300005500,0x33ff33ff11001100,0x4455445544444444,0xddccddcc55005500,0xaaff88ccaaff88cc,0xa8fca8fca0f0a0f0],[0x2222222232323232,0xdddd5555cccc0000,0x5555f5f50000f0f0,0xff555555ff000000,0x33003300ffff3300,0xffccff0000cccc,0x1111000055550000,0xaeaeeeeeaeaeeeee,0x2222323222223232,0xf0f0aaaaf0f0aaaa,0xddddddccddddddcc,0x2222332222223322,0xeeaaeeeeeeaaeeee,0xffffaaaa0000aaaa,0xaaaaeeeeeeeeeeee,0xddddddddddddcccc],[0x2222333322222222,0xd5d5d5d5c0c0c0c0,0x1515151500000000,0xaeaeaeae00000000,0xaeaaaeaaaeaaaeaa,0x1050105010501050,0xffffffffeeaaeeaa,0x1155115500000000,0xfefefefefafafafa,0x1010101050505050,0xaeeeaeeeaeeeaeee,0xeeaeeeaeeeaeeeae,0xfcfcececfcfcecec,0xaeaeaeaeeeeeeeee,0xeeeeeeeeaeaeaeae,0xeaeaeaeaeeeeeeee],[0xffffffffff00aa00,0xffffeeeecccccccc,0xaaeeaaeeeeeeeeee,0x5550555050505050,0x2222222222aa22aa,0x3030303030f030f0,0x2222222222002200,0xeeaaeeaaeeeeeeee,0x5555505050505050,0x3333bbbb0000aaaa,0xffffffffdd00cc00,0x22ff33ff00000000,0xf0f0fcf0f0f0fcf0,0xa8a8fcfca0a0f0f0,0xfcfc0000f0f0,0xa8a0fcf0a8a0fcf0],[0x3131313130303030,0x7755775533003300,0xaaaa8888ffffcccc,0xff55dd55ff00cc00,0x5454000054540000,0x54005400540054,0x5410541054105410,0xffff030300000000,0xfefa0000fefa0000,0xfffffffffcf0fcf0,0xfcf0fcf0,0xf0fcf000f0fcf0,0xfcf0fcf0fcf0,0xaaaafefaaaaafefa,0xffff030f00000000,0xaaaaeeaaaaaaeeaa],[0xf3fff3fff000f000,0x5511440055114400,0xf333f333f000f000,0x33ff33ff30003000,0xbbbbbbbbbabababa,0x4444444454545454,0x4444444455554444,0xffeebbaaffeebbaa,0xffff0a0effff0a0e,0xffffaaee,0xeeffaaff00000000,0xee00aa00ff00ff00,0x5555444455004400,0xffffffffff00cc00,0xffcccc00ffcccc,0x5555555555004400],[0xaaaa8888aaff88cc,0xaa00ee00aa00ee00,0x3232222232322222,0x5454444454544444,0xdc00dd00dc00dd00,0x3333222222222222,0x5555444444444444,0xf8f8f8f8f8f8f8f8,0xffaa0000ffaa,0xfefe0000fefe,0xffff00eeffff00ee,0xffff0f00ffff0f00,0xf0000000f00,0xffff0000f0f0,0xffeeeeeeffeeeeee,0xffff0000ffffff00],[0xff002200ff002200,0xf4f40000f4f4,0xb0b0b0b0b0b0b0b0,0xec00ec00ec00ec00,0x4c4c4c4c4c4c4c4c,0x5f005f005f005f00,0x3700370037003700,0xff00fa00ff00fa00,0xff000500ff000500,0xce00ce00ce00ce00,0x3333020233330202,0xff000a00ff000a00,0x5500550000000000,0x55005500,0x1500150015001500,0x4500450045004500],[0x5500550044004400,0x5500550000005500,0xee00cc00ee00cc00,0x4444cccc4444cccc,0x5500ff005500ff00,0xf3f3a2a2f3f3a2a2,0xffccaa88ffccaa88,0xffffaaaa33332222,0xc0ccccc0c0ccccc,0xcfcfcececfcfcece,0xf000f500f000f500,0xccccffccccccffcc,0xcccc00cccccc00cc,0xff55ff00000000,0xcccccccccccc,0xccccffffcccccccc],[0xcccc0000cccccccc,0xf0f0f0f0a0a0a0a,0xa2a2a2a2a2a2a2a2,0xf0c0f0c0f0c0f0c,0xf0f0f0f0c0c0c0c,0xff00ff0033003300,0xcfcccfcccfcccfcc,0xc0ccc0ccc0ccc0cc,0xc0c0c0ccccccccc,0xafafafafaaaaaaaa,0xcfcfcfcfcccccccc,0xc0c0c0c0cccccccc,0xffaaffaaaaaaaaaa,0xffccffcccccccccc,0xcc00cccccccccc,0xf0f0fafaf0f0fafa],[0x2200330022003300,0x7700330077003300,0xffff5555ffff0000,0x7755330077553300,0x7777333355550000,0x44444444cccccccc,0x3232323230303030,0xfa00fa00f000f000,0x55005500ff00ff00,0x3333222233330000,0xff00aa00ff000000,0xcc00cc00ee00ee00,0xcccccccc44444444,0xff00ff0055005500,0xfeaafeaafeaafeaa,0xffff0300ffff0300],[0xff00fc00ff00fc00,0xff000300ff000300,0xae00ae00ae00ae00,0xffffcc00cc00cc00,0xaaee0000aaee,0x2200220022002200,0x3000300030003000,0xc0f0c0f0c0f0c0f0,0x3300000033000000,0xccff0000ccff0000,0x3300330000000000,0x33003300,0xfff0fcf0fff0fcf0,0xffffcccc,0xaa00aa00ee00ee00,0x2323222223232222],[0xaf00aa00af00aa00,0xcf00cc00cf00cc00,0xcc00cc00cf00cf00,0xff00cc00cc00cc00,0xa0a0aaaaa0a0aaaa,0xfff0ff00fff0ff00,0xff00fff0ff00fff0,0x2a2a2a2a2a2a2a2a,0xdd119911dd009900,0xdd118800dd008800,0xa8a0fcf0a8f0fcf0,0xff118800ff118800,0x6666666666006600,0x2222767622227676,0x9999999999889988,0xdddd8888dd888888],[0x8888dddd8888dd88,0x22ee22aa22ee22aa,0xccee88eeccee88ee,0x3232767632327676,0xdcdc9898dcdc9898,0x3333777722226666,0xdddd9999cccc8888,0xfef0aaa0fef0aaa0,0x3311220033112200,0xeeeeeaeae0e0e0e0,0x1111ee001111ee00,0x6666666666226622,0x6666666622226666,0xfdfdf8f8f0f0f0f0,0xdddd8888d0d08080,0x22fe22fe],[0xdd110000dd00,0x7772222277722222,0x2222777222227772,0x7777222277222222,0x2222777722227722,0xdc508800dc508800,0xfc30a820fc30a820,0xff51aa00ff51aa00,0xdddd8888dcdc8888,0xdddd8888ddcc8888,0x7777222277332222,0xdddd8888ddff88aa,0xeeeeeaeaeaeaeaea,0x8888dddd8888ddcc,0xdddd8888dddd88cc,0xfcfca8ecfcfca8ec],[0xaaeefefeaaeefefe,0xffff22aaffaa22aa,0xdd550000dd00,0x999c999c999c999c,0xdddc888cdddc888c,0x999999999c9c9c9c,0x8888dddd88ccddcc,0x6666666633336666,0xf7f00000f7f00000,0xffff000077000000,0x88ee88ee88ee88ee,0x88ff88ff80f080f0,0x77007700ffff7700,0xfcfc8888fcfc8888,0xfffff8f8f0f0f0f0,0x66006600660066],[0x7770000077700000,0x777000007770,0xfff88888fff88888,0x7770777070707070,0x7777000077000000,0x777700007700,0xffff8888ff888888,0xe4e0e4e0e4e0e4e0,0xe0e0a0a0e0e0a0a,0xefefaaaaefefaaaa,0xfefefafafefefafa,0xffffaaaaeeeeaaaa,0xeeeeaaaaffffaaaa,0xeeeeeaeaeeeeeaea,0xe0e0e4e4e0e0e4e4,0xeeaaee00eeaaee],[0xee44ee00ee44ee00,0x55ff00ee55ff00ee,0xe4e4e4e4e0e0e0e0,0xece0ece0ece0ece0,0x11cc11cc11cc11cc,0x3333eeee3333eeee,0xee22ee00ee22ee,0xecececece0e0e0e0,0x1e1e1e1e1e1e1e1e,0xfef00000fef0,0xff11ee00ff11ee00,0xfef00000fef00000,0x3333333322002200,0xeef0eef0eef0eef0,0x11ff11ff10f010f0,0xee00ee00ffffee00],[0xeeffeeffe0f0e0f0,0x1111eeee1111eeee,0x11111111eeeeeeee,0xeeee0e00eeee0e00,0xfe00ee00fe00ee00,0xee00ee00fe00fe00,0xeee0eee0e0e0e0e0,0x20fc20fc20fc20fc,0xfd30fd30fd30fd30,0x22ff22ff00cc00cc,0xff33ff33dd00dd00,0xffffffffd000d000,0x2fff2fff00000000,0xffffffff0d000d00,0xf2fff2ff00000000,0xfdf0f0f0fdf0f0f0],[0x20f0f0f020f0f0f0,0xffffffffdd000000,0x22ffffff00000000,0xf0f0d000f0f0d00,0xf0f0fdf0f0f0fdf0,0xffffffff0000dd00,0xffff22ff00000000,0xfdf0fdf0f0f0f0f0,0xf0f0f0f0d000d000,0xf0f0f0f0fdf0fdf0,0xd000d000f0f0f0f0,0xfdf0dd00fdf0dd00,0xdf0fdd00df0fdd00,0xfdf0fdf0dd00dd00,0xdd00dd00fdf0fdf0,0xdf0fdf0fdd00dd00],[0xffffdd00dd00dd00,0xff332222ff332222,0xfff02220fff02220,0xffff2222ff002200,0xfffff2f2f0f0f0f0,0xd0d0f0f0f0f0,0xdddddddd55005500,0xd0d08080d0d0808,0xdddd888800000000,0xdddd8888,0xdddddd88dddddd88,0xdddddddddddd8888,0x2222777722222222,0xfe22fe22fe22fe22,0xfefe2222fefe2222,0x2222fefe2222fefe],[0xdcd0dcd0dcd0dcd0,0xff22ee22ff22ee22,0x22ff22ee22ff22ee,0xdcdcdcdcd0d0d0d0,0xddd00000ddd00000,0xddd00000ddd0,0xfff22222fff22222,0xddd0ddd0d0d0d0d0,0xdddd0000dd000000,0xdddd0000dd00,0xffff2222ff222222,0xa0a0f4f4a0a0f4f4,0xbbffbbffb0f0b0f0,0x44004400ffff4400,0x44ff44ff40f040f0,0xbb00bb00ffffbb00],[0x33ff33ff20a020a0,0xb3ffb3ffa0a0a0a0,0xc8ffc8ffc8c8c8c8,0x5510551055105510,0xff320000ff32,0xcdcdcd00cdcdcd00,0xffff00ceffff00ce,0xcecece00cecece00,0xff330a02ff330a02,0xff000a00ffff0a0a,0xcecece0acecece0a,0x23ff23ff00000000,0xd8dcd8dcd8dcd8dc,0xff50fa50ff50fa50,0xdc500000dc50,0xfcfca800fcfca800],[0xfffffaf0f0f0f0f0,0x50f0f0f0f0f0,0xfefcaa00fefcaa00,0xaa00fefcaa00fefc,0xfcfe0000fcfe,0xfcf40000fcf4,0xaafcfe00aafcfe,0x99cc99cc99cc99cc,0xe4f0e4f0e4f0e4f0,0xdddddddd88cc88cc,0x7733222277332222,0x7430743074307430,0x7733773370307030,0x88cc88ccffff88cc,0xfafffaff50005000,0xa0a0f5f0a0a0f5f0],[0xc4f0c4f0c4f0c4f0,0xaaff5500aaff5500,0xffffaaff55000000,0xcccc4400ffff5500,0xaaffaaff55005500,0xffaaaaaaffffaaaa,0xeaffeaffc0c0c0c0,0xeeffeeffcc00cc00,0xaafffaff0000f0f0,0xaaffaaff80c080c0,0x753000007530,0xa8fc88cca8fc88cc,0xaaffaaff0000a0f0,0x8acf88cc8acf88cc,0xa8fca8fc88cc88cc,0x7733773375307530],[0xaaff88cc88cc88cc,0x5450fcf05450fcf0,0x5454fcfc5050f0f0,0xfcffa8aafcffa8aa,0xfc00a800fc00a800,0xfc00a800fc00a8,0xfc00fd00fc00fd00,0xaeaeaaaaaeaeaaaa,0xff30ba30ff30ba30,0xfcf0f8f0fcf0f8f0,0xcc00cc00ffffeeaa,0xf030a020f030a02,0x33003300ffffbbaa,0x3333666633336666,0x3333777700004444,0xcccc8888fcfcf8f8],[0xff55ff00cc44cc,0xccccc8c8fffffafa,0xfc00ec00fc00ec00,0xff00fa00fffffafa,0xff55ff00f050f0,0xcccc8888fcfca8a8,0xff00aa00fff0faf0,0x5555555555000000,0xaaaaaaaaa0a0a0a0,0xff00fa00f000f000,0xcc00cc00ff00ee00,0xfca8fc00fca8fc,0xf8f0fcf0f8f0fcf0,0x5755030057550300,0xfef0fef0fcf0fcf0,0x32fa32fa30f030f0],[0xdc50dc50fcf0fcf0,0xfcfca8a8fcfc0000,0xfefeaaaafcfc0000,0xaaaafefe0000fcfc,0x54505450fcf0fcf0,0xbafabafa30f030f0,0x31f531f530f030f0,0xc4f5c4f5c0f0c0f0,0xaaaa0808ffff0c0c,0xaaaa8800ffffcc00,0x5555dd550000cc00,0xeaffeaff00000000,0x5454540054545400,0xa8eca8eca8eca8ec,0xffffa800ffffa800,0x57ff57ff00000000],[0xceeeceeeceeeceee,0xffff02aaffff02aa,0xabffabff00000000,0xffff03ff00000000,0x5555010055550100,0xfe00aa00fe00aa00,0xffff00aeffff00ae,0xaeaeae00aeaeae00,0xae00ae00aeaeaeae,0xeefaeefaeefaeefa,0xeeaaeeaaffffeeaa,0x5555555554505450,0xffff0000fcf00000,0xfcf00000ffff0000,0xfffffcf0fcf0fcf0,0xffffa8a0ffffa8a0],[0x575f0000575f0000,0x575f575f00000000,0x33fff3ff0000f0f0,0xf3fcf3fcf3fcf3fc,0x5450440054504400,0x33ff33ff000030f0,0x23af22aa23af22aa,0x4505440045054400,0xbbffbbffbafabafa,0x4400440054505450,0x5555440044004400,0x22aa22aa33ff22aa,0x4400440055554400,0xf0f0a0e0f0f0a0e,0xaaee88ccaaee88cc,0x99aa99aa99aa99aa],[0x4455445540504050,0xbbaabbaaffffbbaa,0xc3f0c3f0c3f0c3f0,0xccff3300ccff3300,0xccffccff33003300,0xccee88aaccee88aa,0xccfcccfcc0f0c0f0,0x8caf88aa8caf88aa,0xeeffeeffeafaeafa,0x7755775573507350,0x88aa88aaccff88aa,0xffffbbbbeeeeaaaa,0xcccc8888eeeeaaaa,0xbbbbeeeebbbbeeee,0x5550444055504440,0x5555444450504040],[0xff33ff00cc00cc,0xaaaf888caaaf888c,0xaaaa8888afaf8c8c,0xff33ff00f030f0,0xcceeeeeecceeeeee,0xf5f0f4f0f5f0f4f0,0xffffffff55004400,0xaaffbbff00000000,0x5550545055505450,0xfff0fcf0f0f0f0f0,0xaaaaaaaaaa008800,0x3333333333000000,0x5555dddd5500ddcc,0x5555111155001100,0x55445500004444,0xeeeefefeaaaafafa],[0xffeeeeeeffaaaaaa,0xffffa8a8ffffa0a0,0x575700005f5f0000,0xaaaafefeaaaafafa,0xfcfcfc00f0f0f0,0x23232222afafaaaa,0xffff8800ffffaa00,0x77ff000055ff0000,0x8c8c8888afafaaaa,0xdddc0000dddc,0xffff888cffff888c,0xffffffff00005550,0x3332222233322222,0xfffffffffc00cc00,0x3ff33ff00000000,0xdd00cd00dd00cd00],[0xcd00cd00dd00dd00,0xdddd0000dcdc,0xff00aa00ff00af00,0xdc00dc00dd00dd00,0xf4f4f4f4f4f0f4f0,0x7777000077330000,0xcccc4444cccc4400,0xffff2222ffff22aa,0x5555444455554400,0xffff2222ffff2200,0xffff8888ffff88aa,0x3333222233222222,0xcc00dd00dd00dd00,0xdd00dd00dd00cc00,0xdd00cc00dd00dd00,0xf800f800f800f800],[0xf7f0f7f0f7f0f7f0,0x80f080f080f080f0,0xffffffff77007700,0x88ff88ff00000000,0xff008800ff0088,0xbb88bb88bb88bb88,0x7777444477774444,0xbbbb8888bbbb8888,0x7777777744444444,0xbbbbbbbb88888888,0xf888f888f888f888,0x88f888f888f888f8,0xf8f88888f8f88888,0x8f8f88888f8f8888,0x88888888f8f8f8f8,0xff888888ff888888],[0x7777770077777700,0x88ff888888ff8888,0xffff888888888888,0x7777777777770000,0x88888888ffff8888,0x1f001f001f001f00,0xe000e000e000e00,0xf100f100f100f100,0xef00ef00ef00ef00,0x10f010f010f010f0,0xffffffffee00ee00,0x11ff11ff00000000,0xff110000ff110000,0x1100ff001100ff00,0xff001100ff001100,0xee00ff00ee00ff00],[0x11001100ff00ff00,0xff00ff00ee00ee00,0xfeeefeeefeeefeee,0xeee0eee0eee0eee,0xeefeeefeeefeeefe,0xee0eee0eee0eee0e,0xfefeeeeefefeeeee,0xe0eeeee0e0eeeee,0xeeee0e0eeeee0e0e,0xefefeeeeefefeeee,0xe0e0eeeee0e0eeee,0xeeeeeeeefefefefe,0xeeeeeeee0e0e0e0e,0xeeffeeeeeeffeeee,0xee00eeeeee00eeee,0xeeffeeffeeeeeeee],[0xee00ee00eeeeeeee,0xffffeeeeeeeeeeee,0xeeeeeeeeeeee,0xf200f200f200f200,0xd000d000d000d000,0xd000d000d000d00,0xdd000000dd000000,0xffffdd00ffffdd00,0x22ff000022ff0000,0xdd00dd0000000000,0xdd00dd00,0xf0f02020f0f02020,0xf0f02020f0f0202,0xff002200ff0022,0xffff222200000000,0xffff2222],[0x7722772277227722,0xf222f222f222f222,0x22f222f222f222f2,0xf2f22222f2f22222,0x2f2f22222f2f2222,0x22222222f2f2f2f2,0xff222222ff222222,0x22ff222222ff2222,0xffff222222222222,0xf4f40000f4f40000,0xf400f400f400f400,0xfb00fb00fb00fb00,0xff004400ff004400,0xf444f444f444f444,0xbbb0bbb0bbb0bbb0,0x44f444f444f444f4],[0xf4f44444f4f44444,0x4444f4f44444f4f4,0x4f4f44444f4f4444,0x44444444f4f4f4f4,0xff444444ff444444,0xbbbbbb00bbbbbb00,0x44ff444444ff4444,0x44ff44ff44444444,0xffff444444444444,0xbbbbbbbbbbbb0000,0x1300130013001300,0xb300b300b300b300,0xeca0eca0eca0eca0,0xb3a0b3a0b3a0b3a0,0xececececa0a0a0a0,0xb3b3b3b3a0a0a0a0],[0x3200320032003200,0xff32ff32ff32ff32,0xfac8fac8fac8fac8,0xfa32fa32fa32fa32,0xc8fac8fac8fac8fa,0xfafac8c8fafac8c8,0xfafa3232fafa3232,0x32323232fafafafa,0xc8c8c8c8fafafafa,0xfeccfeccfeccfecc,0xcdcccdcccdcccdcc,0xccccfefeccccfefe,0xfafafa00fafafa00,0xfa00fa00fafafafa,0xce00ce00ce00ce,0x3100310031003100],[0x3b003b003b003b00,0xfdccfdccfdccfdcc,0xfffffffff500f500,0xaff0aff00000000,0xcccc0808cccc0808,0xff000a00ff000a,0xffff0a0a00000000,0xce0ace0ace0ace0a,0xf5c4f5c4f5c4f5c4,0xace0ace0ace0ace,0x3b0a3b0a3b0a3b0a,0xf5f5c4c4f5f5c4c4,0xa0acece0a0acece,0xcececece0a0a0a0a,0x3b3b3b3b0a0a0a0a,0xf5f5f500f5f5f500],[0xaff0aff0a0a0a0a,0x2300230023002300,0x7300730073007300,0x7350735073507350,0x7373737350505050,0x3230323032303230,0xf0f0a000f0f0a000,0xffffaa0000000000,0xeac0eac0eac0eac0,0x54fc54fc54fc54fc,0xae0cae0cae0cae0c,0xba30ba30ba30ba30,0xeeccaa00eeccaa00,0x55ff44cc55ff44cc,0xaa00eeccaa00eecc,0xbb33aa00bb33aa00],[0xeecceeccaa00aa00,0x55ff55ff44cc44cc,0xaa00aa00eecceecc,0xbb33bb33aa00aa00,0xfaf0aa00faf0aa00,0xaa00faf0aa00faf0,0x55ff55ff50f050f0,0xaa00aa00faf0faf0,0xffffaa00aa00aa00,0x55ff55ff55ff0000,0xfca8fca8fca8fca8,0xf3a2f3a2f3a2f3a2,0x33aa33aa33aa33aa,0xffaacc88ffaacc88,0xffaa3322ffaa3322,0xfcfefcfefcfefcfe],[0xc0e0c0e0c0e0c0e,0xffffcceeffffccee,0xccee0000ccee,0xfcf4fcf4fcf4fcf4,0xffffcc44ffffcc44,0xfc54fc54fc54fc54,0xcae0cae0cae0cae,0xff55cc44ff55cc44,0xaaccee00aaccee,0xffffffff44004400,0xfdfcfdfcfdfcfdfc,0xffffffff50005000,0xafffafff00000000,0xffffffff05000500,0xfafffaff00000000,0xffffffff55000000],[0xaaffffff00000000,0xf0f05000f0f0500,0x3333110033331100,0xf5f0f5f0f0f0f0f0,0x50005000f0f0f0f0,0xd5c0d5c0d5c0d5c0,0x5d0c5d0c5d0c5d0c,0x5100510051005100,0x55cc55cc55cc55cc,0xddcc5500ddcc5500,0x5500ddcc5500ddcc,0x5500110055001100,0x7733550077335500,0x4400550044005500,0x55005500ddccddcc,0x5500550011001100],[0x500550005005500,0x5500f5f05500f5f0,0x5500050055000500,0x5000550050005500,0xf5f0f5f055005500,0x5500550005000500,0x550055005500,0x5500550055000000,0xaaffaaffaaff0000,0x1100330011003300,0xbb003300bb003300,0xeeaacc00eeaacc00,0xbbaa3300bbaa3300,0xeeeeccccaaaa0000,0xbbbb3333aaaa0000,0x3333aaaa3333aaaa],[0xccccaaaaccccaaaa,0xffaaaa00ffaaaa,0xff00aaaaff00aaaa,0x3f3f2a2a3f3f2a2a,0x303020203030202,0xc0c08080c0c0808,0xf0f0e0e0f0f0e0e,0xf3f3f2f2f3f3f2f2,0xfff0aaa0fff0aaa,0xf000a000f000a00,0xf0ffa0aaf0ffa0aa,0xc0c4c4c0c0c4c4c,0xf005f000f005f00,0xc0c0c4c4c0c0c4c4,0xf050f000f050f0,0xf0fff0faf0fff0fa],[0xff00aaffffaaaa,0xffffaaaa00ff00aa,0x4444cccccccc,0x5500ff00ff00,0xff00ff00ff00aa00,0xff00ff0000005500,0x3300110033001100,0x3300bb003300bb00,0x3030323230303232,0xf000fa00f000fa00,0xffccddccffccddcc,0xfff0f5f0fff0f5f0,0xffaaff00000000,0xfcfc5454fcfc5454,0xc0caeae0c0caeae,0xcc00eeaacc00eeaa],[0xffcc5544ffcc5544,0xccaaee00ccaaee,0x3300bbaa3300bbaa,0xcccceeee0000aaaa,0xffff5555cccc4444,0xaaaacccceeee,0xffff5555f0f05050,0xffaaff0000aaaa,0xaaaaccccaaaacccc,0x5555cccc5555cccc,0x8800cc008800cc00,0x3311330033113300,0xcccccccc44440000,0x3333333311110000,0x1100110033003300,0xbb00bb0033003300],[0xc8c8c8c8c0c0c0c0,0xfafa0000f0f00000,0xcccc8888cccc0000,0xf0f0a0a0f0f00000,0xf0f0a0a0f0f0000,0xeaeaeaeac0c0c0c0,0x54545454fcfcfcfc,0xaeaeaeae0c0c0c0c,0xbabababa30303030,0xeeaaeeaacc00cc00,0xbbaabbaa33003300,0xeeeeaaaacccc0000,0x55554444ffffcccc,0xaaaaeeee0000cccc,0xbbbbaaaa33330000,0xfaaafaaaf000f000],[0xfafaaaaaf0f00000,0xaaaafafa0000f0f0,0xafafaaaa0f0f0000,0xffaaaaaaff000000,0x3300330022002200,0xccffccff88aa88aa,0xffffccccaaaa8888,0xffff3333aaaa2222,0x3300330077007700,0xff33ff33ff22ff22,0x3300330011001100,0x33003300bb00bb00,0xcc00cc00eeaaeeaa,0x33003300bbaabbaa,0xffffcccc55554444,0xccccaaaaeeee],[0x2200220033003300,0x7700770033003300,0xf500f500f000f000,0x3333111133330000,0xff005500ff000000,0xa8a8a8a8fcfcfcfc,0x5d5d5d5d0c0c0c0c,0x7575757530303030,0x7777555533330000,0xf5f55555f0f00000,0x5f5f55550f0f0000,0xea00ea00ea00ea00,0xf3c0f3c0f3c0f3c0,0xab00ab00ab00ab00,0xfc0cfc0cfc0cfc0c,0xa800a800a800a800],[0x2aa02aa02aa02aa,0xfffffc00fffffc00,0xfc000000fc00,0xfc00fc0000000000,0xabaaabaaabaaabaa,0x5555545455555454,0xaaaa0202aaaa0202,0xff00fffcff00fffc,0xfcfcfc00fcfcfc00,0xfc00fc00fcfcfcfc,0xffffa2a2ffffa2a2,0xfbaafbaafbaafbaa,0x5555040455550404,0xff000c00ff000c00,0xaaaaaeaeaaaaaeae,0xff00f300ff00f300],[0xf3f3f300f3f3f300,0xcff0cff0c0c0c0c,0xba00ba00ba00ba00,0xf2faf2faf2faf2fa,0x30f0000030f0000,0xfcf0fcf000000000,0x30f030f00000000,0xf0f0c000f0f0c00,0xc000c000f0f0f0f0,0xff33cc00ff33cc00,0xcc00fcf0cc00fcf0,0xfcf0fcf0cc00cc00,0xccffcc00ccffcc00,0x33ff33ff33003300,0x33ff33ff33ff0000,0xffcc3300ffcc3300],[0xffff2200ffff2200,0xddff0000ddff0000,0x7755000077550000,0xffffffff30003000,0xcfffcfff00000000,0x5150515051505150,0xfcff0000fcff0000,0x5555110055551100,0xaaaabbaaaaaabbaa,0xfcfffcfff0f0f0f0,0xf3f03300f3f03300,0x300330003003300,0x3300f3f03300f3f0,0x3300030033000300,0x3f0f33003f0f3300,0x3000330030003300],[0x3300330030003000,0x33003300f3f0f3f0,0x3300330003000300,0xffff330033003300,0x330033003300,0x3300330033000000,0xccffccffccff0000,0x3300330000003300,0xffff3333cccc0000,0xaa00bb00aa00bb00,0xffffcccc33330000,0xfff0ccc0fff0ccc0,0xafafaeaeafafaeae,0xf000f300f000f300,0xffffccccf0f0c0c0,0xaa008800aa008800],[0xaa22aa00aa22aa,0xf000c000f000c00,0xff00cc0000000000,0xff00cc00,0xff00cc00ffffcccc,0x5050545450505454,0xf000fc00f000fc00,0x5555555500004444,0xfff03330fff03330,0xf0f0ccccf0f0cccc,0xffff3333f0f03030,0xffff3333ff003300,0xbb00aa00bb00aa00,0xee00ee00aa00aa00,0xffffeeeeffffaaaa,0xa8a8a8a8a0a0a0a0],[0xfcfc0000f0f00000,0x5555444455550000,0xff00cc00ff000000,0xfcccfcccf000f000,0xfcfcccccf0f00000,0xccccfcfc0000f0f0,0xcfcfcccc0f0f0000,0xffccccccff000000,0xaa00aa00bb00bb00,0x555500004444,0xbb00bb00aa00aa00,0xffffbbbbffffaaaa,0x4444000055550000,0xf300f300f000f000,0x88008800aa00aa00,0xc000c000f000f000],[0xc000c000f000f00,0xcc000000ff000000,0xcc000000ff00,0x5555111155550000,0xff003300ff000000,0xf3f33333f0f00000,0x3333f3f30000f0f0,0x3f3f33330f0f0000,0x3222322232223222,0x5444544454445444,0xffff5550ffff5550,0xbbbabbbabbbabbba,0x2232223222322232,0x4454445444544454,0x2322232223222322,0x4544454445444544],[0x5555050055550500,0x3333030033330300,0xfa00aa00fa00aa00,0xfc00cc00fc00cc,0xf3003300f3003300,0xaa00fa00aa00fa00,0x4444545444445454,0xcc00fc00cc00fc00,0x3300f3003300f300,0x4545444445454444,0x3f0033003f003300,0x3232323222222222,0xfa00fa00aa00aa00,0x5454545444444444,0xfc00fc00cc00cc00,0xf300f30033003300],[0xffff5555ffff5050,0x555500005050,0x330033003f003f00,0xaa00aa00fa00fa00,0xcc00cc00fc00fc,0x33003300f300f300,0x2323232322222222,0x4545454544444444,0x5555050555550000,0x3333030333330000,0x44444400444444,0x3322222233222222,0x55555500000000,0x5544444455444444,0x4444440044444400,0x505050005050500],[0xbbbbbbaabbbbbbaa,0x4444554444445544,0x3030333030303330,0x2233222222332222,0x4455444444554444,0x3322332222222222,0x5544554444444444,0x3330333030303030,0x5555550055550000,0x3333330033330000,0xffffccccffffcc00,0x8888888888aa88aa,0xffff3333ffff3300,0x333300003300,0x2222222233223322,0x4444444455445544],[0x2233223322222222,0xfafffafffafafafa,0xffffaaffffffaaaa,0xff00aa00aa00aa00,0xff00330033003300,0xaa00aa00aa00ff00,0x330033003300ff00,0xbbbbbbbbbbbbaaaa,0xcc00cc00cc00ff00,0xcc00cc00ff00cc,0x33003300ff003300,0x4444555544444444,0x5050555550505050,0x3030333330303030,0xff44ff44ff44ff44,0xbbbb0000bbbb0000],[0xffffffff44444444,0xfa00fa00fa00fa,0xf0faf0faf0faf0fa,0xaaaaffff00000000,0xffff0000aaaa,0xf0f0f0f0fafafafa,0xfffffcfcfffffcfc,0xff0cff0cff0cff0c,0xc0c00000c0c,0xffcc0000ffcc,0xaaaa2222aaaa2222,0xff00ffccff00ffcc,0xffffffff0000cccc,0xffff333300000000,0xffff0000cccc,0xffff0000ffffcccc],[0xffff0f0fffff0000,0xffffff00ffff0000,0xffff00ffffff0000]]
def g_in2:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def g_in3:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def g_in4:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def g_in5:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def g_in6:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def s0_T:Nat:=0x2e2e2e2e2e2e2e2e
def s0_R:List Nat:=[0,1,2]
def s0_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s0_B:baseOK s0_T s0_R s0_E=true:=by decide+kernel
def s0_Z:List SliceD:=[]
theorem s0_Z_ok:∀ s ∈ s0_Z,SliceProp true s0_R s0_T s:=fun _ h=>by cases h
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5],[0,4,6,7])
theorem s0_tp:TabsP true s0_R s0_T s0_t:=mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide+kernel)
def s0_PM:List Nat:=[2,4,8,32]
def s0_QM:List Nat:=[1,16,64,0x80]
def s0_C16:=toC16 s0_t.cuts
def s0_K16:=toC16 (s0_t.kws.map mkKwM)
theorem s0_cfg:DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 0x1111 0xffff s0_PM s0_QM s0_C16 s0_K16:=mkDagCfg s0_B s0_tp (by decide+kernel)
def s0_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s0s:=Packed.states g_in3 g_bank 11
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 1 [7]
set_option maxHeartbeats 0 in
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s0h 0 3 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T:Nat:=0xefe0efe0efe0efe
def s1_R:List Nat:=[0,1,2,3]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
theorem s1_s_0:SliceProp true s1_R s1_T (0x5555555555555555,3,[1,2,3],false):=mkSlice (w:=0) s1_B s0_B s0_L (by decide+kernel)
def s1_Z:List SliceD:=[(0x5555555555555555,3,[1,2,3],false)]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=by
 intro s hs;simp only [s1_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s1_s_0
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide+kernel)) (by decide+kernel)
def s1_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x400,0x800]
def s1_QM:List Nat:=[1,0x100,0x1000,0x2000,0x4000,0x8000]
def s1_C16:=toC16 s1_t.cuts
def s1_K16:=toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s1_PM s1_QM s1_C16 s1_K16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s1s:=Packed.states g_in4 g_bank 11
def s1h:=Packed.hints s1_code
def s1_d_3:=s1s 1 [15]
set_option maxHeartbeats 0 in
theorem s1_l_3:LevelN true s1_T 3 s1_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s1h 0 4 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T:Nat:=0x8a808a808a808a8
def s2_R:List Nat:=[0,1,2,3]
def s2_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
def s2_Z:List SliceD:=[]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=fun _ h=>by cases h
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide+kernel)
def s2_PM:List Nat:=[8,32,0x80,0x800]
def s2_QM:List Nat:=[1,2,4,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s2_C16:=toC16 s2_t.cuts
def s2_K16:=toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s2_PM s2_QM s2_C16 s2_K16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s2s:=Packed.states g_in4 g_bank 11
def s2h:=Packed.hints s2_code
def s2_d_3:=s2s 1 [15]
set_option maxHeartbeats 0 in
theorem s2_l_3:LevelN true s2_T 3 s2_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s2h 0 3 [0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T:Nat:=0xaea0aea0aea0aea
def s3_R:List Nat:=[0,1,2,3]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
def s3_Z:List SliceD:=[]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=fun _ h=>by cases h
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide+kernel)
def s3_PM:List Nat:=[2,8,32,64,0x80,0x200,0x800]
def s3_QM:List Nat:=[1,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s3_C16:=toC16 s3_t.cuts
def s3_K16:=toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s3_PM s3_QM s3_C16 s3_K16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s3s:=Packed.states g_in4 g_bank 11
def s3h:=Packed.hints s3_code
def s3_d_3:=s3s 1 [15]
set_option maxHeartbeats 0 in
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s3h 0 3 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T:Nat:=0xacecacecacecacec
def s4_R:List Nat:=[0,1,2,3]
def s4_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
def s4_Z:List SliceD:=[]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=fun _ h=>by cases h
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide+kernel)
def s4_PM:List Nat:=[4,8,32,64,0x80,0x400,0x800,0x2000,0x8000]
def s4_QM:List Nat:=[1,2,16,0x100,0x200,0x1000,0x4000]
def s4_C16:=toC16 s4_t.cuts
def s4_K16:=toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 0 0 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s4_PM s4_QM s4_C16 s4_K16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s4s:=Packed.states g_in4 g_bank 11
def s4h:=Packed.hints s4_code
def s4_d_3:=s4s 1 [15]
set_option maxHeartbeats 0 in
theorem s4_l_3:LevelN true s4_T 3 s4_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s4h 0 3 [0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T:Nat:=0xac00ac00ac00ac
def s5_R:List Nat:=[0,1,2,3]
def s5_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
def s5_Z:List SliceD:=[]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=fun _ h=>by cases h
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide+kernel)
def s5_PM:List Nat:=[4,8,32,0x80]
def s5_QM:List Nat:=[1,2,16,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s5_C16:=toC16 s5_t.cuts
def s5_K16:=toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s5_PM s5_QM s5_C16 s5_K16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s5s:=Packed.states g_in4 g_bank 11
def s5h:=Packed.hints s5_code
def s5_d_3:=s5s 1 [15]
set_option maxHeartbeats 0 in
theorem s5_l_3:LevelN true s5_T 3 s5_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s5h 0 3 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T:Nat:=0xacacacacacacacac
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
def s6_Z:List SliceD:=[]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=fun _ h=>by cases h
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide+kernel)
def s6_PM:List Nat:=[4,8,32,0x80]
def s6_QM:List Nat:=[1,2,16,64]
def s6_C16:=toC16 s6_t.cuts
def s6_K16:=toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 0x1111 0xffff s6_PM s6_QM s6_C16 s6_K16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s6s:=Packed.states g_in3 g_bank 11
def s6h:=Packed.hints s6_code
def s6_d_2:=s6s 1 [7]
set_option maxHeartbeats 0 in
theorem s6_l_2:LevelN true s6_T 2 s6_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s6h 0 3 [0]) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T:Nat:=0xaceeec00aceeec
def s7_R:List Nat:=[0,1,2,3,4]
def s7_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0xffff0000ffff0000,4,[0,1,2,3],false):=mkSlice (w:=16) s7_B s5_B s5_L (by decide+kernel)
theorem s7_s_1:SliceProp true s7_R s7_T (0xa0a0a0a0a0a0a0a,3,[1,3,4],false):=mkSlice (w:=1) s7_B s0_B s0_L (by decide+kernel)
theorem s7_s_2:SliceProp true s7_R s7_T (0xff00ff00ff00ff,4,[0,1,2,4],false):=mkSlice (w:=0) s7_B s4_B s4_L (by decide+kernel)
theorem s7_s_3:SliceProp true s7_R s7_T (0xff000000ff0000,3,[0,1,2],false):=mkSlice (w:=16) s7_B s6_B s6_L (by decide+kernel)
theorem s7_s_4:SliceProp true s7_R s7_T (0xf0f0f0f0f0f0f0f,4,[1,0,3,4],false):=mkSlice (w:=0) s7_B s3_B s3_L (by decide+kernel)
theorem s7_s_5:SliceProp true s7_R s7_T (0x2222222222222222,3,[2,3,4],false):=mkSlice (w:=1) s7_B s0_B s0_L (by decide+kernel)
theorem s7_s_6:SliceProp true s7_R s7_T (0x3333333333333333,4,[0,2,3,4],false):=mkSlice (w:=0) s7_B s2_B s2_L (by decide+kernel)
theorem s7_s_7:SliceProp true s7_R s7_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false):=mkSlice (w:=1) s7_B s1_B s1_L (by decide+kernel)
def s7_Z:List SliceD:=[(0xffff0000ffff0000,4,[0,1,2,3],false),(0xa0a0a0a0a0a0a0a,3,[1,3,4],false),(0xff00ff00ff00ff,4,[0,1,2,4],false),(0xff000000ff0000,3,[0,1,2],false),(0xf0f0f0f0f0f0f0f,4,[1,0,3,4],false),(0x2222222222222222,3,[2,3,4],false),(0x3333333333333333,4,[0,2,3,4],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s7_s_0
 · exact s7_s_1
 · exact s7_s_2
 · exact s7_s_3
 · exact s7_s_4
 · exact s7_s_5
 · exact s7_s_6
 · exact s7_s_7
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5,6,7,9,10,11,13,14,15,18,19,21,23],[0,1,4,8,12,16,17,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[4,8,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x40000,0x80000,0x200000,0x800000]
def s7_QM:List Nat:=[1,2,16,0x100,0x1000,0x10000,0x20000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s7_C16:=toC16 s7_t.cuts
def s7_K16:=toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 8 8 0x1ffff 15 17 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s7_PM s7_QM s7_C16 s7_K16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65541,4) else (12,4)) else (65544,3)) else (bif bt v 2 then (2,3) else (1,3))) else (bif bt v 1 then (65537,2) else (0,2)))
def s7s:=Packed.states g_in5 g_bank 11
def s7h:=Packed.hints s7_code
def s7_d_3:=s7s 2 [0x3567ca4a947c643]
set_option maxHeartbeats 0 in
theorem s7_l_3:LevelN true s7_T 3 s7_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s7h 0 11 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide+kernel)
def s7_x_3:=toC256 s7_d_3
set_option maxHeartbeats 0 in
theorem s7_n_3:2=s7_d_3.length:=rfl
def s7_d_4:=s7s 9 [0xed23e943564b9416a5a947ca5a1ab179f28f93745f286b4a67c62f]
set_option maxHeartbeats 0 in
theorem s7_l_4:LevelN true s7_T 4 s7_d_4:=levelStep_fast (nl:=2) (nx:=s7_x_3) (s7h 4 11 [0x783e]) s7_cfg s7_l_3 s7_n_3 rfl (by decide+kernel)
def s7_x_4:=toC256 s7_d_4
set_option maxHeartbeats 0 in
theorem s7_n_4:9=s7_d_4.length:=rfl
def s7_d_5:=s7s 9 [0xdc3fec3b943b943f0a91f8658fce0fc71c7e35a3f]
set_option maxHeartbeats 0 in
theorem s7_l_5:LevelN true s7_T 5 s7_d_5:=levelStep_fast (nl:=9) (nx:=s7_x_4) (s7h 16 11 [0x104a85b921b]) s7_cfg s7_l_4 s7_n_4 rfl (by decide+kernel)
def s7_x_5:=toC256 s7_d_5
set_option maxHeartbeats 0 in
theorem s7_n_5:9=s7_d_5.length:=rfl
def s7_d_6:=s7s 1 [31]
set_option maxHeartbeats 0 in
theorem s7_l_6:LevelN true s7_T 6 s7_d_6:=levelStep_fast (nl:=9) (nx:=s7_x_5) (s7h 27 11 [0x37c310ab352c162b292f]) s7_cfg s7_l_5 s7_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

def s8_T:Nat:=0x6666666666666666
def s8_R:List Nat:=[0,1]
def s8_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
def s8_Z:List SliceD:=[]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=fun _ h=>by cases h
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[],[[]],[1,2],[0,3])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide+kernel)
def s8_PM:List Nat:=[2,4]
def s8_QM:List Nat:=[1,8]
def s8_C16:=toC16 s8_t.cuts
def s8_K16:=toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 0 0 3 2 2 4 5 15 s8_PM s8_QM s8_C16 s8_K16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s8s:=Packed.states g_in2 g_bank 11
def s8h:=Packed.hints s8_code
def s8_d_2:=s8s 1 [3]
set_option maxHeartbeats 0 in
theorem s8_l_2:LevelN true s8_T 2 s8_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s8h 0 3 [0]) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T:Nat:=0x2c2c2c2c2c2c2c2c
def s9_R:List Nat:=[0,1,2]
def s9_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
theorem s9_s_0:SliceProp true s9_R s9_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s9_B s8_B s8_L (by decide+kernel)
def s9_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=by
 intro s hs;simp only [s9_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s9_s_0
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[],[[]],[2,3,5],[0,1,4,6,7])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide+kernel)) (by decide+kernel)
def s9_PM:List Nat:=[4,8,32]
def s9_QM:List Nat:=[1,2,16,64,0x80]
def s9_C16:=toC16 s9_t.cuts
def s9_K16:=toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 1 1 31 3 5 32 0x421 0x7fff s9_PM s9_QM s9_C16 s9_K16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s9s:=Packed.states g_in3 g_bank 11
def s9h:=Packed.hints s9_code
def s9_d_3:=s9s 1 [7]
set_option maxHeartbeats 0 in
theorem s9_l_3:LevelN true s9_T 3 s9_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s9h 0 4 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T:Nat:=0x388038803880388
def s10_R:List Nat:=[0,1,2,3]
def s10_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0xf0f0f0f0f0f0f0f,4,[0,3,1],false):=mkSlice (w:=0) s10_B s9_B s9_L (by decide+kernel)
def s10_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[0,3,1],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s10_s_0
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[],[[]],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[8,0x80,0x100,0x200]
def s10_QM:List Nat:=[1,2,4,16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s10_C16:=toC16 s10_t.cuts
def s10_K16:=toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 1 1 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s10_PM s10_QM s10_C16 s10_K16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s10s:=Packed.states g_in4 g_bank 11
def s10h:=Packed.hints s10_code
def s10_d_4:=s10s 1 [15]
set_option maxHeartbeats 0 in
theorem s10_l_4:LevelN true s10_T 4 s10_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s10h 0 4 [0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T:Nat:=0x3e3e3e3e3e3e3e3e
def s11_R:List Nat:=[0,1,2]
def s11_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s11_B s8_B s8_L (by decide+kernel)
def s11_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s11_s_0
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,4,5],[0,6,7])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[2,4,8,16,32]
def s11_QM:List Nat:=[1,64,0x80]
def s11_C16:=toC16 s11_t.cuts
def s11_K16:=toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 1 1 7 5 3 8 0x1249 0x7fff s11_PM s11_QM s11_C16 s11_K16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s11s:=Packed.states g_in3 g_bank 11
def s11h:=Packed.hints s11_code
def s11_d_3:=s11s 1 [7]
set_option maxHeartbeats 0 in
theorem s11_l_3:LevelN true s11_T 3 s11_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s11h 0 4 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T:Nat:=0x3ce03ce03ce03ce
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
theorem s12_s_0:SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s12_B s11_B s11_L (by decide+kernel)
def s12_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=by
 intro s hs;simp only [s12_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s12_s_0
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide+kernel)) (by decide+kernel)
def s12_PM:List Nat:=[2,4,8,64,0x80,0x100,0x200]
def s12_QM:List Nat:=[1,16,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s12_C16:=toC16 s12_t.cuts
def s12_K16:=toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 1 1 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s12_PM s12_QM s12_C16 s12_K16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s12s:=Packed.states g_in4 g_bank 11
def s12h:=Packed.hints s12_code
def s12_d_4:=s12s 1 [15]
set_option maxHeartbeats 0 in
theorem s12_l_4:LevelN true s12_T 4 s12_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s12h 0 4 [0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T:Nat:=0x38a038a038a038a
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0xaaaaaaaaaaaaaaaa,3,[3,2,1],true):=mkSlice (w:=1) s13_B s6_B s6_L (by decide+kernel)
theorem s13_s_1:SliceProp true s13_R s13_T (0xf0f0f0f0f0f0f0f,3,[0,3,1],false):=mkSlice (w:=0) s13_B s0_B s0_L (by decide+kernel)
def s13_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[3,2,1],true),(0xf0f0f0f0f0f0f0f,3,[0,3,1],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s13_s_0
 · exact s13_s_1
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[2,8,0x80,0x100,0x200]
def s13_QM:List Nat:=[1,4,16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s13_C16:=toC16 s13_t.cuts
def s13_K16:=toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 2 2 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s13_PM s13_QM s13_C16 s13_K16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65544,1) else (65541,1))
def s13s:=Packed.states g_in4 g_bank 11
def s13h:=Packed.hints s13_code
def s13_d_3:=s13s 2 [0x1c1b1ad1e]
set_option maxHeartbeats 0 in
theorem s13_l_3:LevelN true s13_T 3 s13_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s13h 0 5 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide+kernel)
def s13_x_3:=toC256 s13_d_3
set_option maxHeartbeats 0 in
theorem s13_n_3:2=s13_d_3.length:=rfl
def s13_d_4:=s13s 1 [15]
set_option maxHeartbeats 0 in
theorem s13_l_4:LevelN true s13_T 4 s13_d_4:=levelStep_fast (nl:=2) (nx:=s13_x_3) (s13h 2 5 [25]) s13_cfg s13_l_3 s13_n_3 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T:Nat:=0xefa0efa0efa0efa
def s14_R:List Nat:=[0,1,2,3]
def s14_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s14_B s11_B s11_L (by decide+kernel)
def s14_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s14_s_0
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800]
def s14_QM:List Nat:=[1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def s14_C16:=toC16 s14_t.cuts
def s14_K16:=toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 1 1 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s14_PM s14_QM s14_C16 s14_K16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s14s:=Packed.states g_in4 g_bank 11
def s14h:=Packed.hints s14_code
def s14_d_4:=s14s 1 [15]
set_option maxHeartbeats 0 in
theorem s14_l_4:LevelN true s14_T 4 s14_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s14h 0 4 [0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T:Nat:=0x1a1a1a1a1a1a1a1a
def s15_R:List Nat:=[0,1,2]
def s15_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0x3333333333333333,3,[0,2],false):=mkSlice (w:=0) s15_B s8_B s8_L (by decide+kernel)
def s15_Z:List SliceD:=[(0x3333333333333333,3,[0,2],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s15_s_0
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[],[[]],[1,3,4],[0,2,5,6,7])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[2,8,16]
def s15_QM:List Nat:=[1,4,32,64,0x80]
def s15_C16:=toC16 s15_t.cuts
def s15_K16:=toC16 (s15_t.kws.map mkKwM)
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 1 1 31 3 5 32 0x421 0x7fff s15_PM s15_QM s15_C16 s15_K16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s15s:=Packed.states g_in3 g_bank 11
def s15h:=Packed.hints s15_code
def s15_d_3:=s15s 1 [7]
set_option maxHeartbeats 0 in
theorem s15_l_3:LevelN true s15_T 3 s15_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s15h 0 4 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T:Nat:=0xfe0ea000fe0ea
def s16_R:List Nat:=[0,1,2,3,4]
def s16_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0x5555555555555555,5,[1,2,3,4],false):=mkSlice (w:=0) s16_B s10_B s10_L (by decide+kernel)
theorem s16_s_1:SliceProp true s16_R s16_T (0xff00ff00ff00ff,5,[0,1,4,2],false):=mkSlice (w:=0) s16_B s14_B s14_L (by decide+kernel)
theorem s16_s_2:SliceProp true s16_R s16_T (0xcccccccccccccccc,5,[0,2,3,4],false):=mkSlice (w:=2) s16_B s12_B s12_L (by decide+kernel)
theorem s16_s_3:SliceProp true s16_R s16_T (0x3333333333333333,5,[0,2,3,4],false):=mkSlice (w:=0) s16_B s13_B s13_L (by decide+kernel)
theorem s16_s_4:SliceProp true s16_R s16_T (0x2222222222222222,3,[4,3,2],true):=mkSlice (w:=1) s16_B s6_B s6_L (by decide+kernel)
theorem s16_s_5:SliceProp true s16_R s16_T (0x4444444444444444,4,[2,3,4],false):=mkSlice (w:=2) s16_B s15_B s15_L (by decide+kernel)
theorem s16_s_6:SliceProp true s16_R s16_T (0x55005500550055,4,[1,4,2],false):=mkSlice (w:=0) s16_B s9_B s9_L (by decide+kernel)
theorem s16_s_7:SliceProp true s16_R s16_T (0xcc00cc00cc00cc,4,[0,2,4],false):=mkSlice (w:=2) s16_B s11_B s11_L (by decide+kernel)
def s16_Z:List SliceD:=[(0x5555555555555555,5,[1,2,3,4],false),(0xff00ff00ff00ff,5,[0,1,4,2],false),(0xcccccccccccccccc,5,[0,2,3,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0x2222222222222222,3,[4,3,2],true),(0x4444444444444444,4,[2,3,4],false),(0x55005500550055,4,[1,4,2],false),(0xcc00cc00cc00cc,4,[0,2,4],false)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s16_s_0
 · exact s16_s_1
 · exact s16_s_2
 · exact s16_s_3
 · exact s16_s_4
 · exact s16_s_5
 · exact s16_s_6
 · exact s16_s_7
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(3,[(1,1,2)]),(7,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[],[[]],[1,3,5,6,7,13,14,15,16,17,18,19],[0,2,4,8,9,10,11,12,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[2,8,32,64,0x80,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000]
def s16_QM:List Nat:=[1,4,16,0x100,0x200,0x400,0x800,0x1000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s16_C16:=toC16 s16_t.cuts
def s16_K16:=toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 9 9 0xfffff 12 20 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s16_PM s16_QM s16_C16 s16_K16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65540,5) else (65539,5)) else (9,4)) else (bif bt v 3 then (7,4) else (1,4))) else (bif bt v 2 then (65544,3) else (65541,3))) else (bif bt v 1 then (bif bt v 2 then (65537,3) else (0,3)) else (2,2)))
def s16s:=Packed.states g_in5 g_bank 11
def s16h:=Packed.hints s16_code
def s16_d_3:=s16s 1 [0x9410262]
set_option maxHeartbeats 0 in
theorem s16_l_3:LevelN true s16_T 3 s16_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s16h 0 12 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide+kernel)
def s16_x_3:=toC256 s16_d_3
set_option maxHeartbeats 0 in
theorem s16_n_3:1=s16_d_3.length:=rfl
def s16_d_4:=s16s 7 [0x76d1bbb58de504094c2ae514c004093804427009456]
set_option maxHeartbeats 0 in
theorem s16_l_4:LevelN true s16_T 4 s16_d_4:=levelStep_fast (nl:=1) (nx:=s16_x_3) (s16h 2 12 [0x7e]) s16_cfg s16_l_3 s16_n_3 rfl (by decide+kernel)
def s16_x_4:=toC256 s16_d_4
set_option maxHeartbeats 0 in
theorem s16_n_4:7=s16_d_4.length:=rfl
def s16_d_5:=s16s 6 [0x370fc2047e1563f883f9437003e]
set_option maxHeartbeats 0 in
theorem s16_l_5:LevelN true s16_T 5 s16_d_5:=levelStep_fast (nl:=7) (nx:=s16_x_4) (s16h 34 12 [0x18ac8a13011798c32aefd194245d2af919b]) s16_cfg s16_l_4 s16_n_4 rfl (by decide+kernel)
def s16_x_5:=toC256 s16_d_5
set_option maxHeartbeats 0 in
theorem s16_n_5:6=s16_d_5.length:=rfl
def s16_d_6:=s16s 1 [31]
set_option maxHeartbeats 0 in
theorem s16_l_6:LevelN true s16_T 6 s16_d_6:=levelStep_fast (nl:=6) (nx:=s16_x_5) (s16h 9 12 [0x35a241e]) s16_cfg s16_l_5 s16_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T:Nat:=0x2ac82ac82ac82ac8
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0xa0a0a0a0a0a0a0a0,3,[1,3],false):=mkSlice (w:=5) s17_B s8_B s8_L (by decide+kernel)
theorem s17_s_1:SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s17_B s9_B s9_L (by decide+kernel)
theorem s17_s_2:SliceProp true s17_R s17_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s17_B s0_B s0_L (by decide+kernel)
def s17_Z:List SliceD:=[(0xa0a0a0a0a0a0a0a0,3,[1,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s17_s_0
 · exact s17_s_1
 · exact s17_s_2
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[],[[]],[3,6,7,9,11,13],[0,1,2,4,5,8,10,12,14,15])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[8,64,0x80,0x200,0x800,0x2000]
def s17_QM:List Nat:=[1,2,4,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def s17_C16:=toC16 s17_t.cuts
def s17_K16:=toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 3 3 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s17_PM s17_QM s17_C16 s17_K16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65544,2) else (65541,2)) else (bif bt v 1 then (65537,2) else (1,2)))
def s17s:=Packed.states g_in4 g_bank 11
def s17h:=Packed.hints s17_code
def s17_d_3:=s17s 2 [0x74d4290e976f2a]
set_option maxHeartbeats 0 in
theorem s17_l_3:LevelN true s17_T 3 s17_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s17h 0 6 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide+kernel)
def s17_x_3:=toC256 s17_d_3
set_option maxHeartbeats 0 in
theorem s17_n_3:2=s17_d_3.length:=rfl
def s17_d_4:=s17s 3 [0x2a0f841f0e91b]
set_option maxHeartbeats 0 in
theorem s17_l_4:LevelN true s17_T 4 s17_d_4:=levelStep_fast (nl:=2) (nx:=s17_x_3) (s17h 4 6 [98]) s17_cfg s17_l_3 s17_n_3 rfl (by decide+kernel)
def s17_x_4:=toC256 s17_d_4
set_option maxHeartbeats 0 in
theorem s17_n_4:3=s17_d_4.length:=rfl
def s17_d_5:=s17s 1 [15]
set_option maxHeartbeats 0 in
theorem s17_l_5:LevelN true s17_T 5 s17_d_5:=levelStep_fast (nl:=3) (nx:=s17_x_4) (s17h 4 6 [0x863]) s17_cfg s17_l_4 s17_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T:Nat:=0xeeefaea0eeefaea
def s18_R:List Nat:=[0,1,2,3,4]
def s18_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
theorem s18_s_0:SliceProp true s18_R s18_T (0x5555555555555555,6,[1,2,3,4],false):=mkSlice (w:=0) s18_B s17_B s17_L (by decide+kernel)
def s18_Z:List SliceD:=[(0x5555555555555555,6,[1,2,3,4],false)]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=by
 intro s hs;simp only [s18_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s18_s_0
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[],[[]],[1,3,5,6,7,9,11,12,13,14,15,17,18,19,21,22,23,25,26,27],[0,2,4,8,10,16,20,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide+kernel)) (by decide+kernel)
def s18_PM:List Nat:=[2,8,32,64,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000]
def s18_QM:List Nat:=[1,4,16,0x100,0x400,0x10000,0x100000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s18_C16:=toC16 s18_t.cuts
def s18_K16:=toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 1 1 0xfff 20 12 0x1000 (ofL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s18_PM s18_QM s18_C16 s18_K16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s18s:=Packed.states g_in5 g_bank 11
def s18h:=Packed.hints s18_code
def s18_d_6:=s18s 1 [31]
set_option maxHeartbeats 0 in
theorem s18_l_6:LevelN true s18_T 6 s18_d_6:=levelStep_fast (nl:=0) (nx:=[]) (s18h 0 4 [0]) s18_cfg (LevelN_nil true s18_T 5) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T:Nat:=0x88b088b088b088b0
def s19_R:List Nat:=[0,1,2,3]
def s19_E:List (Nat×Nat×Nat):=[(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s19_B s6_B s6_L (by decide+kernel)
theorem s19_s_1:SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f0,3,[3,1,0],true):=mkSlice (w:=4) s19_B s0_B s0_L (by decide+kernel)
def s19_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,3,[3,1,0],true)]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=by
 intro s hs;simp only [s19_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s19_s_0
 · exact s19_s_1
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[16,32,0x80,0x800,0x8000]
def s19_QM:List Nat:=[1,2,4,8,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s19_C16:=toC16 s19_t.cuts
def s19_K16:=toC16 (s19_t.kws.map mkKwM)
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 2 2 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s19_PM s19_QM s19_C16 s19_K16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65537,1))
def s19s:=Packed.states g_in4 g_bank 11
def s19h:=Packed.hints s19_code
def s19_d_3:=s19s 2 [0x3b0dc01e]
set_option maxHeartbeats 0 in
theorem s19_l_3:LevelN true s19_T 3 s19_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s19h 0 5 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide+kernel)
def s19_x_3:=toC256 s19_d_3
set_option maxHeartbeats 0 in
theorem s19_n_3:2=s19_d_3.length:=rfl
def s19_d_4:=s19s 1 [15]
set_option maxHeartbeats 0 in
theorem s19_l_4:LevelN true s19_T 4 s19_d_4:=levelStep_fast (nl:=2) (nx:=s19_x_3) (s19h 3 5 [22]) s19_cfg s19_l_3 s19_n_3 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T:Nat:=0x1afa1afa1afa1afa
def s20_R:List Nat:=[0,1,2,3]
def s20_E:List (Nat×Nat×Nat):=[(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s20_B s15_B s15_L (by decide+kernel)
def s20_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s20_s_0
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[],[[]],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x800,0x1000]
def s20_QM:List Nat:=[1,4,0x100,0x400,0x2000,0x4000,0x8000]
def s20_C16:=toC16 s20_t.cuts
def s20_K16:=toC16 (s20_t.kws.map mkKwM)
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 1 1 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s20_PM s20_QM s20_C16 s20_K16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s20s:=Packed.states g_in4 g_bank 11
def s20h:=Packed.hints s20_code
def s20_d_4:=s20s 1 [15]
set_option maxHeartbeats 0 in
theorem s20_l_4:LevelN true s20_T 4 s20_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s20h 0 4 [0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T:Nat:=0x3efe3efe3efe3efe
def s21_R:List Nat:=[0,1,2,3]
def s21_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s21_B s11_B s11_L (by decide+kernel)
def s21_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s21_s_0
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def s21_QM:List Nat:=[1,0x100,0x4000,0x8000]
def s21_C16:=toC16 s21_t.cuts
def s21_K16:=toC16 (s21_t.kws.map mkKwM)
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 1 1 15 12 4 16 0x111111111111 0xffffffffffff s21_PM s21_QM s21_C16 s21_K16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s21s:=Packed.states g_in4 g_bank 11
def s21h:=Packed.hints s21_code
def s21_d_4:=s21s 1 [15]
set_option maxHeartbeats 0 in
theorem s21_l_4:LevelN true s21_T 4 s21_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s21h 0 4 [0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T:Nat:=0x6e6e6e6e6e6e6e6e
def s22_R:List Nat:=[0,1,2]
def s22_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f0,3,[0,1],false):=mkSlice (w:=4) s22_B s8_B s8_L (by decide+kernel)
def s22_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s22_s_0
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,5,6],[0,4,7])
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[2,4,8,32,64]
def s22_QM:List Nat:=[1,16,0x80]
def s22_C16:=toC16 s22_t.cuts
def s22_K16:=toC16 (s22_t.kws.map mkKwM)
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 1 1 7 5 3 8 0x1249 0x7fff s22_PM s22_QM s22_C16 s22_K16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s22s:=Packed.states g_in3 g_bank 11
def s22h:=Packed.hints s22_code
def s22_d_3:=s22s 1 [7]
set_option maxHeartbeats 0 in
theorem s22_l_3:LevelN true s22_T 3 s22_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s22h 0 4 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T:Nat:=0x3ceffce03ceffce
def s23_R:List Nat:=[0,1,2,3,4]
def s23_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0x505050505050505,4,[1,3,4],false):=mkSlice (w:=0) s23_B s22_B s22_L (by decide+kernel)
theorem s23_s_1:SliceProp true s23_R s23_T (0xf0f00000f0f0000,4,[0,1,3],false):=mkSlice (w:=16) s23_B s11_B s11_L (by decide+kernel)
theorem s23_s_2:SliceProp true s23_R s23_T (0xaaaaaaaaaaaaaaaa,5,[4,3,2,1],true):=mkSlice (w:=1) s23_B s19_B s19_L (by decide+kernel)
theorem s23_s_3:SliceProp true s23_R s23_T (0x5050505050505050,3,[1,3,4],false):=mkSlice (w:=4) s23_B s0_B s0_L (by decide+kernel)
theorem s23_s_4:SliceProp true s23_R s23_T (0xffff0000ffff0000,5,[0,1,2,3],false):=mkSlice (w:=16) s23_B s12_B s12_L (by decide+kernel)
theorem s23_s_5:SliceProp true s23_R s23_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false):=mkSlice (w:=0) s23_B s21_B s21_L (by decide+kernel)
theorem s23_s_6:SliceProp true s23_R s23_T (0x5555000055550000,4,[1,2,3],false):=mkSlice (w:=16) s23_B s15_B s15_L (by decide+kernel)
theorem s23_s_7:SliceProp true s23_R s23_T (0x5555555555555555,5,[1,2,3,4],false):=mkSlice (w:=0) s23_B s20_B s20_L (by decide+kernel)
theorem s23_s_8:SliceProp true s23_R s23_T (0xa0a0a0a0a0a0a0a0,3,[1,3,4],false):=mkSlice (w:=5) s23_B s0_B s0_L (by decide+kernel)
def s23_Z:List SliceD:=[(0x505050505050505,4,[1,3,4],false),(0xf0f00000f0f0000,4,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,5,[4,3,2,1],true),(0x5050505050505050,3,[1,3,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0x5555000055550000,4,[1,2,3],false),(0x5555555555555555,5,[1,2,3,4],false),(0xa0a0a0a0a0a0a0a0,3,[1,3,4],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s23_s_0
 · exact s23_s_1
 · exact s23_s_2
 · exact s23_s_3
 · exact s23_s_4
 · exact s23_s_5
 · exact s23_s_6
 · exact s23_s_7
 · exact s23_s_8
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(2,[(0,0,1)]),(7,[]),(8,[])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[],[[]],[1,2,3,6,7,8,9,10,11,12,13,14,15,17,18,19,22,23,24,25],[0,4,5,16,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[2,4,8,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x2000000]
def s23_QM:List Nat:=[1,16,32,0x10000,0x100000,0x200000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s23_C16:=toC16 s23_t.cuts
def s23_K16:=toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 10 10 0xfff 20 12 0x1000 (ofL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s23_PM s23_QM s23_C16 s23_K16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65539,4) else (65538,4)) else (65544,3)) else (bif bt v 2 then (65541,3) else (65537,3))) else (bif bt v 1 then (bif bt v 2 then (2,3) else (1,3)) else (0,2)))
def s23s:=Packed.states g_in5 g_bank 11
def s23h:=Packed.hints s23_code
def s23_d_3:=s23s 1 [0x65de3861]
set_option maxHeartbeats 0 in
theorem s23_l_3:LevelN true s23_T 3 s23_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s23h 0 13 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide+kernel)
def s23_x_3:=toC256 s23_d_3
set_option maxHeartbeats 0 in
theorem s23_n_3:1=s23_d_3.length:=rfl
def s23_d_4:=s23s 7 [0x5e30472e517a6e8bc32ef11ef1c259ca8590cb3859]
set_option maxHeartbeats 0 in
theorem s23_l_4:LevelN true s23_T 4 s23_d_4:=levelStep_fast (nl:=1) (nx:=s23_x_3) (s23h 2 13 [0x79]) s23_cfg s23_l_3 s23_n_3 rfl (by decide+kernel)
def s23_x_4:=toC256 s23_d_4
set_option maxHeartbeats 0 in
theorem s23_n_4:7=s23_d_4.length:=rfl
def s23_d_5:=s23s 6 [0x1785e607f507e1963f083f383b]
set_option maxHeartbeats 0 in
theorem s23_l_5:LevelN true s23_T 5 s23_d_5:=levelStep_fast (nl:=7) (nx:=s23_x_4) (s23h 34 13 [0x53b928b9566912538c24ca88c2447e05]) s23_cfg s23_l_4 s23_n_4 rfl (by decide+kernel)
def s23_x_5:=toC256 s23_d_5
set_option maxHeartbeats 0 in
theorem s23_n_5:6=s23_d_5.length:=rfl
def s23_d_6:=s23s 1 [31]
set_option maxHeartbeats 0 in
theorem s23_l_6:LevelN true s23_T 6 s23_d_6:=levelStep_fast (nl:=6) (nx:=s23_x_5) (s23h 8 13 [0x28b7e2]) s23_cfg s23_l_5 s23_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T:Nat:=0x2aea2aea2aea2aea
def s24_R:List Nat:=[0,1,2,3]
def s24_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s24_B s0_B s0_L (by decide+kernel)
def s24_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s24_s_0
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[],[[]],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[2,8,32,64,0x80,0x200,0x800,0x2000]
def s24_QM:List Nat:=[1,4,16,0x100,0x400,0x1000,0x4000,0x8000]
def s24_C16:=toC16 s24_t.cuts
def s24_K16:=toC16 (s24_t.kws.map mkKwM)
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s24_PM s24_QM s24_C16 s24_K16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s24s:=Packed.states g_in4 g_bank 11
def s24h:=Packed.hints s24_code
def s24_d_3:=s24s 1 [15]
set_option maxHeartbeats 0 in
theorem s24_l_3:LevelN true s24_T 3 s24_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s24h 0 4 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T:Nat:=0x3aa03aa03aa03aa
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
theorem s25_s_0:SliceProp true s25_R s25_T (0x3333333333333333,3,[0,3,2],false):=mkSlice (w:=0) s25_B s0_B s0_L (by decide+kernel)
def s25_Z:List SliceD:=[(0x3333333333333333,3,[0,3,2],false)]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=by
 intro s hs;simp only [s25_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s25_s_0
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[],[[]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide+kernel)) (by decide+kernel)
def s25_PM:List Nat:=[2,8,32,0x80,0x100,0x200]
def s25_QM:List Nat:=[1,4,16,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s25_C16:=toC16 s25_t.cuts
def s25_K16:=toC16 (s25_t.kws.map mkKwM)
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s25_PM s25_QM s25_C16 s25_K16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s25s:=Packed.states g_in4 g_bank 11
def s25h:=Packed.hints s25_code
def s25_d_3:=s25s 1 [15]
set_option maxHeartbeats 0 in
theorem s25_l_3:LevelN true s25_T 3 s25_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s25h 0 4 [0]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T:Nat:=0x88a088a088a088a0
def s26_R:List Nat:=[0,1,2,3]
def s26_E:List (Nat×Nat×Nat):=[(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
def s26_Z:List SliceD:=[]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=fun _ h=>by cases h
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide)) (by decide+kernel)
def s26_PM:List Nat:=[32,0x80,0x800,0x8000]
def s26_QM:List Nat:=[1,2,4,8,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s26_C16:=toC16 s26_t.cuts
def s26_K16:=toC16 (s26_t.kws.map mkKwM)
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s26_PM s26_QM s26_C16 s26_K16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s26s:=Packed.states g_in4 g_bank 11
def s26h:=Packed.hints s26_code
def s26_d_3:=s26s 1 [15]
set_option maxHeartbeats 0 in
theorem s26_l_3:LevelN true s26_T 3 s26_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s26h 0 3 [0]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T:Nat:=0x38aaaaa038aaaaa
def s27_R:List Nat:=[0,1,2,3,4]
def s27_E:List (Nat×Nat×Nat):=[(0,0,1),(1,21,23),(2,17,21),(3,16,24),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
theorem s27_s_0:SliceProp true s27_R s27_T (0xffff0000ffff0000,5,[0,1,2,3],false):=mkSlice (w:=16) s27_B s13_B s13_L (by decide+kernel)
theorem s27_s_1:SliceProp true s27_R s27_T (0xf000f000f000f00,3,[0,4,1],false):=mkSlice (w:=8) s27_B s0_B s0_L (by decide+kernel)
theorem s27_s_2:SliceProp true s27_R s27_T (0x3300330033003300,3,[0,4,2],false):=mkSlice (w:=8) s27_B s0_B s0_L (by decide+kernel)
theorem s27_s_3:SliceProp true s27_R s27_T (0xf0f00000f0f0000,3,[0,3,1],false):=mkSlice (w:=16) s27_B s0_B s0_L (by decide+kernel)
theorem s27_s_4:SliceProp true s27_R s27_T (0x3333333333333333,4,[0,3,4,2],false):=mkSlice (w:=0) s27_B s3_B s3_L (by decide+kernel)
theorem s27_s_5:SliceProp true s27_R s27_T (0xf0f0f0f0f0f0f0f,4,[0,3,4,1],false):=mkSlice (w:=0) s27_B s24_B s24_L (by decide+kernel)
theorem s27_s_6:SliceProp true s27_R s27_T (0xff00ff00ff00ff00,4,[0,1,2,4],false):=mkSlice (w:=8) s27_B s25_B s25_L (by decide+kernel)
theorem s27_s_7:SliceProp true s27_R s27_T (0xaaaaaaaaaaaaaaaa,4,[4,3,2,1],true):=mkSlice (w:=1) s27_B s26_B s26_L (by decide+kernel)
def s27_Z:List SliceD:=[(0xffff0000ffff0000,5,[0,1,2,3],false),(0xf000f000f000f00,3,[0,4,1],false),(0x3300330033003300,3,[0,4,2],false),(0xf0f00000f0f0000,3,[0,3,1],false),(0x3333333333333333,4,[0,3,4,2],false),(0xf0f0f0f0f0f0f0f,4,[0,3,4,1],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0xaaaaaaaaaaaaaaaa,4,[4,3,2,1],true)]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=by
 intro s hs;simp only [s27_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s27_s_0
 · exact s27_s_1
 · exact s27_s_2
 · exact s27_s_3
 · exact s27_s_4
 · exact s27_s_5
 · exact s27_s_6
 · exact s27_s_7
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(0,[(1,1,2)]),(4,[]),(5,[]),(6,[]),(7,[])]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[],[[]],[1,3,5,7,9,11,13,15,17,19,23,24,25],[0,2,4,6,8,10,12,14,16,18,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide+kernel)) (by decide+kernel)
def s27_PM:List Nat:=[2,8,32,0x80,0x200,0x800,0x2000,0x8000,0x20000,0x80000,0x800000,0x1000000,0x2000000]
def s27_QM:List Nat:=[1,4,16,64,0x100,0x400,0x1000,0x4000,0x10000,0x40000,0x100000,0x200000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s27_C16:=toC16 s27_t.cuts
def s27_K16:=toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 9 9 0x7ffff 13 19 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s27_PM s27_QM s27_C16 s27_K16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65544,4) else (65537,4)) else (65541,3)) else (bif bt v 2 then (2,3) else (1,3))) else (0,1))
def s27s:=Packed.states g_in5 g_bank 11
def s27h:=Packed.hints s27_code
def s27_d_4:=s27s 2 [0x1c14592837]
set_option maxHeartbeats 0 in
theorem s27_l_4:LevelN true s27_T 4 s27_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s27h 1 12 [0]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide+kernel)
def s27_x_4:=toC256 s27_d_4
set_option maxHeartbeats 0 in
theorem s27_n_4:2=s27_d_4.length:=rfl
def s27_d_5:=s27s 6 [0x168767076707f307e1ee3f143f]
set_option maxHeartbeats 0 in
theorem s27_l_5:LevelN true s27_T 5 s27_d_5:=levelStep_fast (nl:=2) (nx:=s27_x_4) (s27h 14 12 [0x51331065e]) s27_cfg s27_l_4 s27_n_4 rfl (by decide+kernel)
def s27_x_5:=toC256 s27_d_5
set_option maxHeartbeats 0 in
theorem s27_n_5:6=s27_d_5.length:=rfl
def s27_d_6:=s27s 1 [31]
set_option maxHeartbeats 0 in
theorem s27_l_6:LevelN true s27_T 6 s27_d_6:=levelStep_fast (nl:=6) (nx:=s27_x_5) (s27h 18 12 [0x49d7cd3d5c19]) s27_cfg s27_l_5 s27_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 7 := lowSearch s27_B s27_l_6 (by decide +kernel)

def s28_T:Nat:=0xa8aca8aca8aca8ac
def s28_R:List Nat:=[0,1,2,3]
def s28_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s28_B:baseOK s28_T s28_R s28_E=true:=by decide+kernel
def s28_Z:List SliceD:=[]
theorem s28_Z_ok:∀ s ∈ s28_Z,SliceProp true s28_R s28_T s:=fun _ h=>by cases h
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide)) (by decide+kernel)
def s28_PM:List Nat:=[4,8,32,0x80,0x800,0x2000,0x8000]
def s28_QM:List Nat:=[1,2,16,64,0x100,0x200,0x400,0x1000,0x4000]
def s28_C16:=toC16 s28_t.cuts
def s28_K16:=toC16 (s28_t.kws.map mkKwM)
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s28_PM s28_QM s28_C16 s28_K16:=mkDagCfg s28_B s28_tp (by decide+kernel)
def s28_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s28s:=Packed.states g_in4 g_bank 11
def s28h:=Packed.hints s28_code
def s28_d_3:=s28s 1 [15]
set_option maxHeartbeats 0 in
theorem s28_l_3:LevelN true s28_T 3 s28_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s28h 0 3 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T:Nat:=0xa8acececa8acecec
def s29_R:List Nat:=[0,1,2,3,4]
def s29_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,18,26),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s29_B:baseOK s29_T s29_R s29_E=true:=by decide+kernel
theorem s29_s_0:SliceProp true s29_R s29_T (0xff00ff00ff00ff,4,[0,1,2,4],false):=mkSlice (w:=0) s29_B s4_B s4_L (by decide+kernel)
theorem s29_s_1:SliceProp true s29_R s29_T (0xffff0000ffff0000,4,[0,1,2,3],false):=mkSlice (w:=16) s29_B s28_B s28_L (by decide+kernel)
def s29_Z:List SliceD:=[(0xff00ff00ff00ff,4,[0,1,2,4],false),(0xffff0000ffff0000,4,[0,1,2,3],false)]
theorem s29_Z_ok:∀ s ∈ s29_Z,SliceProp true s29_R s29_T s:=by
 intro s hs;simp only [s29_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s29_s_0
 · exact s29_s_1
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[],[[]],[2,3,5,6,7,10,11,13,14,15,18,19,21,23,27,29,31],[0,1,4,8,9,12,16,17,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s29_tp:TabsP true s29_R s29_T s29_t:=mkTabsP (cutsGood s29_Z_ok (by decide+kernel)) (by decide+kernel)
def s29_PM:List Nat:=[4,8,32,64,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x40000,0x80000,0x200000,0x800000,0x8000000,0x20000000,0x80000000]
def s29_QM:List Nat:=[1,2,16,0x100,0x200,0x1000,0x10000,0x20000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def s29_C16:=toC16 s29_t.cuts
def s29_K16:=toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg:DagCfg true s29_R s29_T s29_E s29_t 2 2 0x7fff 17 15 0x8000 (ofL [0x200040008001,0x200040008001,0x200040008001,0x200040008001,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s29_PM s29_QM s29_C16 s29_K16:=mkDagCfg s29_B s29_tp (by decide+kernel)
def s29_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65544,2) else (65537,2)) else (0,1))
def s29s:=Packed.states g_in5 g_bank 11
def s29h:=Packed.hints s29_code
def s29_d_3:=s29s 2 [0x6ac4e16a36]
set_option maxHeartbeats 0 in
theorem s29_l_3:LevelN true s29_T 3 s29_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s29h 0 5 [0]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide+kernel)
def s29_x_3:=toC256 s29_d_3
set_option maxHeartbeats 0 in
theorem s29_n_3:2=s29_d_3.length:=rfl
def s29_d_4:=s29s 5 [0x1286e1ae2fa837102ff437]
set_option maxHeartbeats 0 in
theorem s29_l_4:LevelN true s29_T 4 s29_d_4:=levelStep_fast (nl:=2) (nx:=s29_x_3) (s29h 1 5 [3]) s29_cfg s29_l_3 s29_n_3 rfl (by decide+kernel)
def s29_x_4:=toC256 s29_d_4
set_option maxHeartbeats 0 in
theorem s29_n_4:5=s29_d_4.length:=rfl
def s29_d_5:=s29s 1 [31]
set_option maxHeartbeats 0 in
theorem s29_l_5:LevelN true s29_T 5 s29_d_5:=levelStep_fast (nl:=5) (nx:=s29_x_4) (s29h 9 5 [0x2c9]) s29_cfg s29_l_4 s29_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T:Nat:=0x8888b0a08888b0a0
def s30_R:List Nat:=[0,1,2,3,4]
def s30_E:List (Nat×Nat×Nat):=[(0,4,5),(1,12,14),(2,1,5),(3,4,12),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s30_B:baseOK s30_T s30_R s30_E=true:=by decide+kernel
theorem s30_s_0:SliceProp true s30_R s30_T (0xff00ff00ff00ff00,5,[0,1,2,4],false):=mkSlice (w:=8) s30_B s19_B s19_L (by decide+kernel)
def s30_Z:List SliceD:=[(0xff00ff00ff00ff00,5,[0,1,2,4],false)]
theorem s30_Z_ok:∀ s ∈ s30_Z,SliceProp true s30_R s30_T s:=by
 intro s hs;simp only [s30_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s30_s_0
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s30_t:Tabs:=(s30_C.map (mkCut true s30_Z),[],[[]],[5,7,12,13,15,19,23,27,31],[0,1,2,3,4,6,8,9,10,11,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s30_tp:TabsP true s30_R s30_T s30_t:=mkTabsP (cutsGood s30_Z_ok (by decide+kernel)) (by decide+kernel)
def s30_PM:List Nat:=[32,0x80,0x1000,0x2000,0x8000,0x80000,0x800000,0x8000000,0x80000000]
def s30_QM:List Nat:=[1,2,4,8,16,64,0x100,0x200,0x400,0x800,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s30_C16:=toC16 s30_t.cuts
def s30_K16:=toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg:DagCfg true s30_R s30_T s30_E s30_t 1 1 0x7fffff 9 23 0x800000 (ofL [0x400000800001,0x80000100000200,0x20000040000,16]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffff]) s30_PM s30_QM s30_C16 s30_K16:=mkDagCfg s30_B s30_tp (by decide+kernel)
def s30_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s30s:=Packed.states g_in5 g_bank 11
def s30h:=Packed.hints s30_code
def s30_d_5:=s30s 1 [31]
set_option maxHeartbeats 0 in
theorem s30_l_5:LevelN true s30_T 5 s30_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s30h 0 4 [0]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def s31_T:Nat:=0x88ba88ba88ba88ba
def s31_R:List Nat:=[0,1,2,3]
def s31_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s31_B:baseOK s31_T s31_R s31_E=true:=by decide+kernel
def s31_Z:List SliceD:=[]
theorem s31_Z_ok:∀ s ∈ s31_Z,SliceProp true s31_R s31_T s:=fun _ h=>by cases h
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s31_t:Tabs:=(s31_C.map (mkCut true s31_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
theorem s31_tp:TabsP true s31_R s31_T s31_t:=mkTabsP (cutsGood s31_Z_ok (by decide)) (by decide+kernel)
def s31_PM:List Nat:=[2,8,16,32,0x80,0x800,0x8000]
def s31_QM:List Nat:=[1,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s31_C16:=toC16 s31_t.cuts
def s31_K16:=toC16 (s31_t.kws.map mkKwM)
theorem s31_cfg:DagCfg true s31_R s31_T s31_E s31_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s31_PM s31_QM s31_C16 s31_K16:=mkDagCfg s31_B s31_tp (by decide+kernel)
def s31_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s31s:=Packed.states g_in4 g_bank 11
def s31h:=Packed.hints s31_code
def s31_d_3:=s31s 1 [15]
set_option maxHeartbeats 0 in
theorem s31_l_3:LevelN true s31_T 3 s31_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s31h 0 3 [0]) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T:Nat:=0xa8fcac00a8fcac
def s32_R:List Nat:=[0,1,2,3,4]
def s32_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s32_B:baseOK s32_T s32_R s32_E=true:=by decide+kernel
theorem s32_s_0:SliceProp true s32_R s32_T (0xff00ff00ff00ff,4,[0,1,2,4],false):=mkSlice (w:=0) s32_B s28_B s28_L (by decide+kernel)
theorem s32_s_1:SliceProp true s32_R s32_T (0x3333333333333333,4,[2,0,3,4],false):=mkSlice (w:=0) s32_B s2_B s2_L (by decide+kernel)
theorem s32_s_2:SliceProp true s32_R s32_T (0xcccccccccccccccc,4,[4,3,2,0],true):=mkSlice (w:=2) s32_B s31_B s31_L (by decide+kernel)
def s32_Z:List SliceD:=[(0xff00ff00ff00ff,4,[0,1,2,4],false),(0x3333333333333333,4,[2,0,3,4],false),(0xcccccccccccccccc,4,[4,3,2,0],true)]
theorem s32_Z_ok:∀ s ∈ s32_Z,SliceProp true s32_R s32_T s:=by
 intro s hs;simp only [s32_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s32_s_0
 · exact s32_s_1
 · exact s32_s_2
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s32_t:Tabs:=(s32_C.map (mkCut true s32_Z),[],[[]],[2,3,5,7,10,11,12,13,14,15,19,21,23],[0,1,4,6,8,9,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp:TabsP true s32_R s32_T s32_t:=mkTabsP (cutsGood s32_Z_ok (by decide+kernel)) (by decide+kernel)
def s32_PM:List Nat:=[4,8,32,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x200000,0x800000]
def s32_QM:List Nat:=[1,2,16,64,0x100,0x200,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s32_C16:=toC16 s32_t.cuts
def s32_K16:=toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg:DagCfg true s32_R s32_T s32_E s32_t 3 3 0x7ffff 13 19 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s32_PM s32_QM s32_C16 s32_K16:=mkDagCfg s32_B s32_tp (by decide+kernel)
def s32_code (v:Nat):Nat×Nat:=(bif bt v 0 then (1,1) else (1,1))
def s32s:=Packed.states g_in5 g_bank 11
def s32h:=Packed.hints s32_code
def s32_d_5:=s32s 1 [31]
set_option maxHeartbeats 0 in
theorem s32_l_5:LevelN true s32_T 5 s32_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s32h 2 6 [0]) s32_cfg (LevelN_nil true s32_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 6 := lowSearch s32_B s32_l_5 (by decide +kernel)

def s33_T:Nat:=0xeee2eee2eee2eee2
def s33_R:List Nat:=[0,1,2,3]
def s33_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem s33_B:baseOK s33_T s33_R s33_E=true:=by decide+kernel
theorem s33_s_0:SliceProp true s33_R s33_T (0xf0f0f0f0f0f0f0f,3,[3,0,1],false):=mkSlice (w:=0) s33_B s6_B s6_L (by decide+kernel)
def s33_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[3,0,1],false)]
theorem s33_Z_ok:∀ s ∈ s33_Z,SliceProp true s33_R s33_T s:=by
 intro s hs;simp only [s33_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s33_s_0
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s33_t:Tabs:=(s33_C.map (mkCut true s33_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
theorem s33_tp:TabsP true s33_R s33_T s33_t:=mkTabsP (cutsGood s33_Z_ok (by decide+kernel)) (by decide+kernel)
def s33_PM:List Nat:=[2,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s33_QM:List Nat:=[1,4,8,16,0x100,0x1000]
def s33_C16:=toC16 s33_t.cuts
def s33_K16:=toC16 (s33_t.kws.map mkKwM)
theorem s33_cfg:DagCfg true s33_R s33_T s33_E s33_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s33_PM s33_QM s33_C16 s33_K16:=mkDagCfg s33_B s33_tp (by decide+kernel)
def s33_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s33s:=Packed.states g_in4 g_bank 11
def s33h:=Packed.hints s33_code
def s33_d_3:=s33s 1 [15]
set_option maxHeartbeats 0 in
theorem s33_l_3:LevelN true s33_T 3 s33_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s33h 0 4 [0]) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 4 := lowSearch s33_B s33_l_3 (by decide +kernel)

def stop_T:Nat:=0x22ee76fe20f074f0
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,10,11),(1,8,10),(2,0,4),(3,2,10),(4,10,26),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem stop_s_0:SliceProp true stop_R stop_T (0xf0000000000,3,[0,1],false):=mkSlice (w:=40) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1:SliceProp true stop_R stop_T (0x404040404040404,3,[5,3,4],false):=mkSlice (w:=2) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2:SliceProp true stop_R stop_T (0x44444444,3,[2,3,4],false):=mkSlice (w:=2) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3:SliceProp true stop_R stop_T (0x55005500550055,4,[1,2,5,4],false):=mkSlice (w:=0) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4:SliceProp true stop_R stop_T (0xf0f00000f0f,6,[5,1,3,0],false):=mkSlice (w:=0) stop_B s17_B s17_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5:SliceProp true stop_R stop_T (0x55000000550000,3,[1,2,5],false):=mkSlice (w:=16) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6:SliceProp true stop_R stop_T (0x33000000330000,3,[0,2,5],false):=mkSlice (w:=16) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7:SliceProp true stop_R stop_T (0xf0f0f0f000000000,5,[3,1,4,0],true):=mkSlice (w:=36) stop_B s19_B s19_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8:SliceProp true stop_R stop_T (0xff0000000000,4,[2,0,1],false):=mkSlice (w:=40) stop_B s11_B s11_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9:SliceProp true stop_R stop_T (0x4444444444444444,4,[2,5,3,4],false):=mkSlice (w:=2) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10:SliceProp true stop_R stop_T (0xcccc,3,[2,3,0],false):=mkSlice (w:=2) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11:SliceProp true stop_R stop_T (0xff000000ff00,5,[2,5,1,0],false):=mkSlice (w:=8) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12:SliceProp true stop_R stop_T (0x3333000033330000,4,[0,2,5,3],false):=mkSlice (w:=16) stop_B s28_B s28_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13:SliceProp true stop_R stop_T (0xff00ff00,5,[2,0,4,1],false):=mkSlice (w:=8) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14:SliceProp true stop_R stop_T (0x3333333333333333,6,[0,2,5,3,4],false):=mkSlice (w:=0) stop_B s29_B s29_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15:SliceProp true stop_R stop_T (0x33003300330033,4,[0,2,5,4],false):=mkSlice (w:=0) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16:SliceProp true stop_R stop_T (0xffff0000ffff0000,6,[0,2,5,1,3],false):=mkSlice (w:=16) stop_B s32_B s32_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17:SliceProp true stop_R stop_T (0xf0000000f00,4,[5,1,0],false):=mkSlice (w:=8) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18:SliceProp true stop_R stop_T (0x5555555555555555,7,[1,2,5,3,4],false):=mkSlice (w:=0) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19:SliceProp true stop_R stop_T (0xf0f0000000000000,3,[0,1,3],false):=mkSlice (w:=52) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20:SliceProp true stop_R stop_T (0xc0c00000c0c,3,[5,3,0],false):=mkSlice (w:=2) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21:SliceProp true stop_R stop_T (0xff000000ff0000,4,[2,5,0,1],false):=mkSlice (w:=16) stop_B s33_B s33_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22:SliceProp true stop_R stop_T (0xf000f0000000000,4,[0,4,1],false):=mkSlice (w:=40) stop_B s15_B s15_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23:SliceProp true stop_R stop_T (0xf000f000f000f00,5,[5,0,4,1],false):=mkSlice (w:=8) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24:SliceProp true stop_R stop_T (0xcccc0000cccc,4,[2,5,3,0],false):=mkSlice (w:=2) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25:SliceProp true stop_R stop_T (0xf0f00000f0f00000,4,[3,1,5,0],true):=mkSlice (w:=20) stop_B s31_B s31_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26:SliceProp true stop_R stop_T (0xf000f000,3,[1,4,0],true):=mkSlice (w:=12) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27:SliceProp true stop_R stop_T (0xffff00000000,5,[2,0,1,3],false):=mkSlice (w:=32) stop_B s21_B s21_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28:SliceProp true stop_R stop_T (0xff00ff00ff00ff00,7,[2,5,0,4,1],false):=mkSlice (w:=8) stop_B s16_B s16_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29:SliceProp true stop_R stop_T (0xf0f00000000,4,[0,1,3],false):=mkSlice (w:=32) stop_B s22_B s22_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30:SliceProp true stop_R stop_T (0xffffffff,7,[2,0,4,1,3],false):=mkSlice (w:=0) stop_B s27_B s27_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31:SliceProp true stop_R stop_T (0xffffffff00000000,7,[2,0,4,1,3],false):=mkSlice (w:=32) stop_B s23_B s23_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32:SliceProp true stop_R stop_T (0xff00,3,[2,1,0],false):=mkSlice (w:=8) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33:SliceProp true stop_R stop_T (0xf0f000000000000,3,[0,1,3],false):=mkSlice (w:=48) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34:SliceProp true stop_R stop_T (0xf0f0f0f0,4,[3,1,4,0],true):=mkSlice (w:=4) stop_B s26_B s26_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35:SliceProp true stop_R stop_T (0xf0f00000f0f0000,4,[5,0,1,3],false):=mkSlice (w:=16) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,6,[3,1,4,5,0],true):=mkSlice (w:=4) stop_B s30_B s30_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37:SliceProp true stop_R stop_T (0xf000f00000000000,3,[1,4,0],true):=mkSlice (w:=44) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38:SliceProp true stop_R stop_T (0xffff0000ffff,7,[2,5,1,3,0],false):=mkSlice (w:=0) stop_B s18_B s18_L (by decide+kernel)
def stop_Z:List SliceD:=[(0xf0000000000,3,[0,1],false),(0x404040404040404,3,[5,3,4],false),(0x44444444,3,[2,3,4],false),(0x55005500550055,4,[1,2,5,4],false),(0xf0f00000f0f,6,[5,1,3,0],false),(0x55000000550000,3,[1,2,5],false),(0x33000000330000,3,[0,2,5],false),(0xf0f0f0f000000000,5,[3,1,4,0],true),(0xff0000000000,4,[2,0,1],false),(0x4444444444444444,4,[2,5,3,4],false),(0xcccc,3,[2,3,0],false),(0xff000000ff00,5,[2,5,1,0],false),(0x3333000033330000,4,[0,2,5,3],false),(0xff00ff00,5,[2,0,4,1],false),(0x3333333333333333,6,[0,2,5,3,4],false),(0x33003300330033,4,[0,2,5,4],false),(0xffff0000ffff0000,6,[0,2,5,1,3],false),(0xf0000000f00,4,[5,1,0],false),(0x5555555555555555,7,[1,2,5,3,4],false),(0xf0f0000000000000,3,[0,1,3],false),(0xc0c00000c0c,3,[5,3,0],false),(0xff000000ff0000,4,[2,5,0,1],false),(0xf000f0000000000,4,[0,4,1],false),(0xf000f000f000f00,5,[5,0,4,1],false),(0xcccc0000cccc,4,[2,5,3,0],false),(0xf0f00000f0f00000,4,[3,1,5,0],true),(0xf000f000,3,[1,4,0],true),(0xffff00000000,5,[2,0,1,3],false),(0xff00ff00ff00ff00,7,[2,5,0,4,1],false),(0xf0f00000000,4,[0,1,3],false),(0xffffffff,7,[2,0,4,1,3],false),(0xffffffff00000000,7,[2,0,4,1,3],false),(0xff00,3,[2,1,0],false),(0xf0f000000000000,3,[0,1,3],false),(0xf0f0f0f0,4,[3,1,4,0],true),(0xf0f00000f0f0000,4,[5,0,1,3],false),(0xf0f0f0f0f0f0f0f0,6,[3,1,4,5,0],true),(0xf000f00000000000,3,[1,4,0],true),(0xffff0000ffff,7,[2,5,1,3,0],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(4,[(0,1,2)]),(28,[(1,2,3)]),(29,[]),(30,[]),(31,[]),(30,[(1,1,2)]),(28,[(1,2,4)]),(31,[(1,1,2)]),(13,[(1,1,2)]),(32,[]),(4,[(0,1,3)]),(4,[(2,1,3)]),(33,[]),(34,[]),(18,[(1,2,3)]),(31,[(0,3,4)]),(28,[(2,2,4)]),(28,[(3,2,4)]),(18,[(1,1,2)]),(30,[(3,1,2)]),(31,[(1,1,3)]),(35,[]),(28,[(1,2,4),(1,2,3)]),(18,[(0,0,4)]),(18,[(2,0,3)]),(14,[(3,0,4)]),(31,[(3,1,3)]),(18,[(1,1,3)]),(18,[(3,1,4)]),(18,[(2,2,3)]),(7,[(0,0,1)]),(28,[(0,2,4)]),(18,[(3,2,4)]),(31,[(2,1,3)]),(28,[(1,0,4)]),(31,[(1,1,3),(1,1,2)]),(31,[(2,1,3),(3,5,4)]),(28,[(1,2,3),(2,2,4)]),(31,[(0,1,3)]),(36,[(2,2,4)]),(14,[(1,2,3)]),(31,[(2,1,3),(1,1,2)]),(14,[(1,2,3),(2,5,0)]),(7,[(2,2,3)]),(14,[(0,1,4)]),(18,[(1,2,3),(0,5,0)]),(30,[(2,0,2)]),(31,[(0,3,4),(1,1,2)]),(13,[(2,0,3)]),(14,[(2,1,3)]),(14,[(1,0,3)]),(30,[(2,0,1)]),(31,[(1,1,3),(1,1,2),(0,3,4)]),(18,[(1,2,3),(0,5,4)]),(31,[(0,3,4),(1,1,3)]),(4,[(0,1,2),(3,4,0)]),(30,[(0,0,3)]),(28,[(2,2,4),(1,5,3)]),(28,[(0,2,4),(1,5,3)]),(18,[(1,1,3),(0,5,4)]),(31,[(1,1,3),(0,5,4)]),(31,[(0,3,4),(3,1,3)]),(14,[(1,2,3),(0,5,4)]),(4,[(2,1,3),(0,1,2)]),(18,[(3,2,4),(3,5,0)]),(28,[(1,0,4),(1,2,3)]),(18,[(2,0,3),(3,5,4)]),(28,[(2,2,4),(1,0,4)]),(37,[]),(18,[(1,2,3),(2,0,3)]),(30,[(2,0,1),(1,1,2)]),(38,[(2,2,4),(0,2,3)]),(18,[(1,2,3),(2,5,0)]),(28,[(2,2,4),(1,2,3),(1,4,0)]),(28,[(0,2,4),(1,0,4)]),(30,[(2,0,1),(3,5,3)])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[],[[]],[4,5,6,7,10,12,13,14,20,21,22,23,29,33,34,35,36,37,38,39,41,42,44,45,46,49,50,51,53,54,55,57,61],[0,1,2,3,8,9,11,15,16,17,18,19,24,25,26,27,28,30,31,32,40,43,47,48,52,56,58,59,60,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[16,32,64,0x80,0x400,0x1000,0x2000,0x4000,0x100000,0x200000,0x400000,0x800000,0x20000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x20000000000,0x40000000000,0x100000000000,0x200000000000,0x400000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x200000000000000,0x2000000000000000]
def stop_QM:List Nat:=[1,2,4,8,0x100,0x200,0x800,0x8000,0x10000,0x20000,0x40000,0x80000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x40000000,0x80000000,0x100000000,0x10000000000,0x80000000000,0x800000000000,0x1000000000000,0x10000000000000,0x100000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16:=toC16 stop_t.cuts
def stop_K16:=toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 105 105 0x7fffffff 33 31 0x80000000 (ofL [0x80000001,0x200000004,0x800000010,0x2000000040,0x8000000100,0x20000000400,0x80000001000,0x200000004000,0x800000010000,0x2000000040000,0x8000000100000,0x20000000400000,0x80000001000000,0x200000004000000,0x800000010000000,0x40000000,0x100000002]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) stop_PM stop_QM stop_C16 stop_K16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (73,12) else (61,12)) else (68,11)) else (bif bt v 10 then (66,11) else (64,11))) else (bif bt v 9 then (bif bt v 10 then (63,11) else (60,11)) else (bif bt v 10 then (58,11) else (20,11)))) else (bif bt v 8 then (bif bt v 9 then (69,10) else (67,10)) else (bif bt v 9 then (62,10) else (57,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (56,10) else (55,10)) else (bif bt v 9 then (53,10) else (52,10))) else (bif bt v 8 then (bif bt v 9 then (51,10) else (50,10)) else (bif bt v 9 then (49,10) else (48,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (47,10) else (46,10)) else (bif bt v 9 then (44,10) else (43,10))) else (bif bt v 8 then (bif bt v 9 then (41,10) else (30,10)) else (bif bt v 9 then (25,10) else (3,10)))) else (bif bt v 7 then (bif bt v 8 then (54,9) else (45,9)) else (bif bt v 8 then (42,9) else (40,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (39,9) else (37,9)) else (bif bt v 8 then (36,9) else (35,9))) else (bif bt v 7 then (bif bt v 8 then (26,9) else (14,9)) else (bif bt v 8 then (12,9) else (11,9)))) else (bif bt v 6 then (bif bt v 7 then (38,8) else (33,8)) else (bif bt v 7 then (32,8) else (31,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (29,8) else (24,8)) else (bif bt v 7 then (23,8) else (4,8))) else (bif bt v 6 then (65540,7) else (28,7))) else (bif bt v 5 then (bif bt v 6 then (27,7) else (22,7)) else (bif bt v 6 then (21,7) else (18,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (13,7) else (7,7)) else (bif bt v 6 then (6,7) else (5,7))) else (bif bt v 5 then (65544,6) else (65541,6))) else (bif bt v 4 then (bif bt v 5 then (65538,6) else (19,6)) else (bif bt v 5 then (17,6) else (16,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (15,6) else (10,6)) else (bif bt v 5 then (9,6) else (8,6))) else (bif bt v 4 then (65543,5) else (65542,5))) else (bif bt v 3 then (bif bt v 4 then (65539,5) else (65537,5)) else (2,4)))) else (bif bt v 1 then (bif bt v 2 then (65536,3) else (1,3)) else (0,2)))
def stops:=Packed.states g_in6 g_bank 11
def stoph:=Packed.hints stop_code
def stop_d_2:=stops 2 [0x24b90e8c021190e8c0]
set_option maxHeartbeats 0 in
theorem stop_l_2:LevelN true stop_T 2 stop_d_2:=levelStep_fast (nl:=0) (nx:=[]) (stoph 0 108 [0]) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide+kernel)
def stop_x_2:=toC256 stop_d_2
set_option maxHeartbeats 0 in
theorem stop_n_2:2=stop_d_2.length:=rfl
def stop_d_3:=stops 17 [0x4641a01ba1243a400d2e90e9000b7081a617e80001c49661021c422680928cc07022000892d000830dd04110044001108a001063301c00060e49c010f9d37cc4,0x479459143892dd18411e1243a401dc5d148388]
set_option maxHeartbeats 0 in
theorem stop_l_3:LevelN true stop_T 3 stop_d_3:=levelStep_fast (nl:=2) (nx:=stop_x_2) (stoph 4 108 [0xb48169]) stop_cfg stop_l_2 stop_n_2 rfl (by decide+kernel)
def stop_x_3:=toC256 stop_d_3
set_option maxHeartbeats 0 in
theorem stop_n_3:17=stop_d_3.length:=rfl
abbrev stopL4:=LevelN true stop_T 4
theorem stopg4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 3 105 105 17 0x7fffffff 0x80000000 (ofL [0x80000001,0x200000004,0x800000010,0x2000000040,0x8000000100,0x20000000400,0x80000001000,0x200000004000,0x800000010000,0x2000000040000,0x8000000100000,0x20000000400000,0x80000001000000,0x200000004000000,0x800000010000000,0x40000000,0x100000002]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_3 Wp hs=true):stopL4 Wp:=levelStep_fast (nl:=17) (nx:=stop_x_3) hs stop_cfg stop_l_3 stop_n_3 rfl h
def stopd4_0:=stops 40 [0x26b80e8003307648000d78cc0901e0410225203c08d14e40418844f00418fa4d404105a4f9d04082d320d4082d29be6a0216934b91011128d0819045430208c6,0x411400008844e80008fa4cc0830410d209080021df41110034739020c1045c90220008d2e50020c60208900018124240006021df48020c16039110019812018,0xd96c631e127a0720418218339060411269c800d24664e4007d633272000c319939000224b3a11047800411403c0820a0a401060823841020c106c844111000dd,0x4186e82328604d1cac0830]
set_option maxHeartbeats 0 in
theorem stopl4_0:stopL4 stopd4_0:=stopg4 (stoph 13 108 [0x4b02d205a402d20589758169]) (by decide+kernel)
def stopd4_1:=stops 40 [0x27204f801c9318725dcca60039226e722208f0bd32827ca4874821490e8e40dd6c38d20dd041072208811089a20871a5c880928c04112016b1980e8c87849cc6,0x99416e1a617e6505b841c1a68105b841d21100b708382fd10440092cc308f0010720479384a30038d2e40820c61a30cf1a594611e004a4cac8784a4c60025236,0x37420e908806c8490e9041c990e8e40921c3a41021a90e90428f34e8c608ba43a48071a5ce9021c6974844023ba8e38860490e9200811a1a617e8205b895869,0xfb643a39]
set_option maxHeartbeats 0 in
theorem stopl4_1:stopL4 stopd4_1:=stopg4 (stoph 15 114 [0x902d35d385d7481665a40b49969]) (by decide+kernel)
def stopd4_2:=stops 9 [0x8f90e8ca18390e8e40dd90e8ca08f0c174650608d8ba393214591c11e1073a40b20490e9041e190e8e4]
set_option maxHeartbeats 0 in
theorem stopl4_2:stopL4 stopd4_2:=stopg4 (stoph 7 121 [0x8b52c0b32eb02eb]) (by decide+kernel)
def stop_d_4:=(stopd4_0++(stopd4_1++stopd4_2))
theorem stop_l_4:stopL4 stop_d_4:=(LA stopl4_0 (LA stopl4_1 stopl4_2))
def stop_x_4:=toC256 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4:89=stop_d_4.length:=by decide+kernel
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 105 105 89 0x7fffffff 0x80000000 (ofL [0x80000001,0x200000004,0x800000010,0x2000000040,0x8000000100,0x20000000400,0x80000001000,0x200000004000,0x800000010000,0x2000000040000,0x8000000100000,0x20000000400000,0x80000001000000,0x200000004000000,0x800000010000000,0x40000000,0x100000002]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nl:=89) (nx:=stop_x_4) hs stop_cfg stop_l_4 stop_n_4 rfl h
def stopd5_0:=stops 40 [0x93acec000872cec0008fbcec000854ce400093a4ec7811c573bf8e2b9df47178ef6373bc8fc4269ce55a72822bb809395dc037cae4e304573bb822b884c224ab,0x5020899140411212a750e682081924041093c3248a81048c8a0234f0c730234d1019241810418e654001062a0ca800208822a04f842199837cae001bfc8ea000,0xa5041032480820a69e809306c08a0889468633950888208194454103484515146840c8a2a041b022822208206490a342063d1]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 19 108 [0x329d7cd02d225ca68c589a088b4b]) (by decide+kernel)
def stopd5_1:=stops 40 [0x821f8a601c2082064906020cb930043c61b02486a20836049078c206c092020c6b022908106c08a020cbb026030106c098021e308192404103e4f41e30d80e6,0x2064901063533d01040c42e8a10a8208191404105a4d404105a4d2280820b49e9093b42064521020c69140418d2e44010634b9300418d2e45060708208196018,0x30f39e81be1031e80830a19e80821289e808fdc31e80831fa9e80820621b4c03741040c98023450c7a27782087a023f30c7a020818865141e5041032285ce08,0x5220821e81]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 16 110 [0x18759859a9ac0bae18a4d82c3]) (by decide+kernel)
def stopd5_2:=stops 40 [0x6c38e60830410e5000820e490006fa03380024f53b00021853b00024f33b00024f13b00021cf3900020fb390a542063d0a4c2063d01040c1129806682081930,0x80ec3c08224ea3c24e5b000490225280cd00092250001040894a0334002089404182087a0429e0411243d10104490f02082c292000468a761e0580f40836c538,0xcc074001980ec0008d6043210005810c00097604a000c0581280830410e61826a08ea135045700180ad25000124f8920808208760039]
set_option maxHeartbeats 0 in
theorem stopl5_2:stopL5 stopd5_2:=stopg5 (stoph 36 116 [0xac0b07f3444b345287f1123f8efe6881605e7d205a40fe70f899103]) (by decide+kernel)
def stopd5_3:=stops 40 [0x22c026a0821d80060209d960003012e4a0002c01229222000b02480016014749001e05812401804b4ec0028b80ec00093dcec049ef80ec1030580ec0009e0cec,0x2420008d2188800221d49015221d3b1100043c292003472b00023473b1100041172c00011a5c8400046972500011a5c86220030104580609a820894001af1808,0x7200041077d240008fccec0008210ca18007941044305541043b00023533b00020842e8610a8004110c000821aeca222000821a5121000413b2890800d78208a,0x27c82089200043be]
set_option maxHeartbeats 0 in
theorem stopl5_3:stopL5 stopd5_3:=stopg5 (stoph 35 122 [0x222c82cad1969102c6b00b102d25645996942ccb1390d112e534]) (by decide+kernel)
def stopd5_4:=stops 40 [0xce76000df08760004286761e0cf041124005d20822480011aa84490414002088200047ee7600047ea7622000836422880010421b4a0006e8208940f480041104,0x892002c33276000df307600044a67600046ae18a920004105052808f000822501060821c80020c104491100c80822880024839321e041124440010470a200083,0xaa0921d8001243f94900027873b00024842e8610a8004910c04913ecec007d6092248001126862a480013c29d80066461cec001b233276003591993b00061824,0x4908650c003ca0922182]
set_option maxHeartbeats 0 in
theorem stopl5_4:stopL5 stopd5_4:=stopg5 (stoph 44 132 [0x45a6b02d245896922ccb72da968bc2fcbdfd206da170b37f33f58c8ac8a3228844805d6221]) (by decide+kernel)
def stopd5_5:=stops 40 [0x1ff9d85d60921d80011fe9d800127f9d82920921d80011fd9d800d2412449000278d3b000278b3b01244fd3b00024843694000dd0491281810490ec0009e24ec,0xc44781504901502ed3b05241503b251e0541243c0a8062a483020a81d8880021834900024828294047800491280009004ec0830490ec009241d80049d21d8001,0x35ba475000dda4750c08209139860413c89d830208784ec08304d8e64400365b20cf1e08ae003cb48ce0024e58ce0830540ec0024f40ec0443f40e]
set_option maxHeartbeats 0 in
theorem stopl5_5:stopL5 stopd5_5:=stopg5 (stoph 15 142 [0x216902f3e904b02d39f520969]) (by decide+kernel)
def stopd5_6:=stops 40 [0x480a760004a12760004a0e760a4825053b052412819d80012019d80012809d810608364ce001ba082e50a440037412140037437cea001ba085b52808f0148ea,0xe760418250f3b020c12869d88823c0024280641273380022973b000250b3b0104a8a09d47810a09d48b21e0483003c24e7304182706700c81be67000dfd06700,0x10ec07a17782c0760c0e1c0748c0ebc07c075e02f060f1e03a45ac6023a826f0178d87083981041c212435d0410f408f00f26750478004a2294000480]
set_option maxHeartbeats 0 in
theorem stopl5_6:stopL5 stopd5_6:=stopg5 (stoph 23 133 [0x19c095d5fdd7c08fc902530902537a04a6024327201238093c9024f09]) (by decide+kernel)
def stopd5_7:=stops 40 [0x42041062514840877cd5041072e4c010cd9a5c8c220469722208744d2e46058c60208908c0920f1180820e4c05ac60208940c043be788b58208760c041062530,0xe546f1250410e41250410e5041073a4901041c1a692020839c22808228a9e80836420e451106e820888822112e412898ef9e808fa49d0410624d2280820e348a,0x92825193b1e5c717808305d1d81be2724f110825173b0114c8b79d81ba0871b424ad8a76c39d1ccd870699ccd8738358365b0e359106eb634d]
set_option maxHeartbeats 0 in
theorem stopl5_7:stopL5 stopd5_7:=stopg5 (stoph 50 123 [0x267013583b7009ac1ed416dc096d9f7f0f87d4175f02675b804c60267010b8098c042692c083d45812f83102072c2812f84097c03f6f7325025b24c17dc095c9,0x1a68604d60]) (by decide+kernel)
def stopd5_8:=stops 40 [0x5f286384f8529431ca0e7473141c1a673141d20f428382fcf428f0224e32839c1ac5070a79ac13e35650c7291893ce6181c250e31850b1e270a463d036de64bc,0xe51474d309f51b2869911942f131ca0ae9789aa5071789ac13e5073a41827ca0e0d341827ca0e908a04f941c17e8a04f9408934c27c334a1a650224d84e309f3,0x6185e9cc4ae17a5712a85e91c002f7e1cc7850449d4784a4b62000d94ea081f228f41411212a756a0838e6281b66c67a04f9119451d40c27d46c88ca20613]
set_option maxHeartbeats 0 in
theorem stopl5_8:stopL5 stopd5_8:=stopg5 (stoph 10 155 [0x80b8e535338acca05a4d]) (by decide+kernel)
def stopd5_9:=stops 40 [0xd86ce17a57000bd2593b023c2f4aa08f0bd2b823c005e9d410617a5722c817a67004092b8005e8439d83a617a5710c817a670079d2b8808985e9d401e6c2f4ea,0x3380094b833806429b3388005213a880051f3a833c50d89d8004a4b19c00724a600186284dd240830828e60025210e61826a28ea0030b0a4a04d4515c2e27051,0x834092b9104780148500c825267094a0495c004a641d828254504eac8a46571e142827522c878520c00f0949cc8800a1b149020c538]
set_option maxHeartbeats 0 in
theorem stopl5_9:stopL5 stopd5_9:=stopg5 (stoph 32 157 [0xb62c4b49e816902d280a852240b5bfa49173e9a17d405a4df52]) (by decide+kernel)
def stopd5_10:=stops 40 [0x41c49c228107082492041842472800838924839ea4ae7a71c570a90e8ec0b57a52b9e8c2d4ae09f1c925c725e84a716b1828ea52779f25c23c02929d401494ae,0x81f26a888847c7288894e91e53a389e181c212674a068e2786cd4a424ce9135e455bd58de3054cb1e2b102cae369d848f41250848e5083893a49020e0d324920,0x103c706338f0608938ce076be3b1f7cb072852b07c72beb1e0e920fac1d281680ae5422211f20aa823e1c8a2a0]
set_option maxHeartbeats 0 in
theorem stopl5_10:stopL5 stopd5_10:=stopg5 (stoph 8 160 [0x77cf9fcf8a5a77f]) (by decide+kernel)
def stopd5_11:=stops 40 [0xf278840f90bb3d14040f93d03b437c3983b43783a88076863a862ec1561da29a57200c2866b040f91072fe082032487830a09c600207c9ca0062d019ca85c487,0x42800778ce9d8114c4b508a5e5a8418b2c6a90081f26a840f952d394207ca959ca105a4f9cc7082d22ba6a841691c6b42081f26a840f95c788b49a5c698c081,0x202a0ae00a03c4ec200038cdb50a1831c5b10481c6750034b2acf0408938cdac216a00a7c21ca0140449d419a0141d4400071a]
set_option maxHeartbeats 0 in
theorem stopl5_11:stopL5 stopd5_11:=stopg5 (stoph 11 110 [0x1498075c0526ce1f01c700e18070c92d]) (by decide+kernel)
def stopd5_12:=stops 40 [0x140839d82d6a0ae0835010e600a02043a480141aec832200a0d20d080282c860050597250304d541d426aa0ae0031476489ebc2b4aea082256bd68de20318ae,0x8609a9a32d100186903135344780186bb20626ab8ab08308176730028f08734200582ed0c1826a176750018582ed281350bb2b80281413a823c0283a8029995c,0x41843463800838d20c00710e9cc0078471cc1061171c60020e5c91220069720626a1d6558418c087180181021d21003020e48]
set_option maxHeartbeats 0 in
theorem stopl5_12:stopL5 stopd5_12:=stopg5 (stoph 19 165 [0x4b48502d272816253940b5055255254e7d3b2e7c]) (by decide+kernel)
def stopd5_13:=stops 40 [0xd033c3a81cc10630653801831c73004e12ac01259568823c00440c06408390600107484900041c17e921e0828271841847063800839c20c014d4ae006d610e5,0xd400a5e41d801edc21cec08f0038ca7b51c573d98e2b823c00e32f21e41331f21e0af31721e1c63643c38c700386c4e6c87b619cf63b0ae006d3b0e620226003,0x18104043a423020e1091221820d20630bccd1965421f620b2425421f75842425421f658f1537085aa0a8e2d87ac20e3d023c03dc9]
set_option maxHeartbeats 0 in
theorem stopl5_13:stopL5 stopd5_13:=stopg5 (stoph 25 135 [0xf815193a7f538047e00a7c054e4815380a8c902a334287c4814f9267]) (by decide+kernel)
def stopd5_14:=stops 40 [0x422810234705fa2816e39d19416e3834cca0b712b1c6d05b8e906d05b8608e3682dc705f9b416e1071a4f7a38ae7bb1c57041c224248107080bf49020e106906,0x1d436a1dbf0e61b50ed2b88061d830df06315cf7f18ae8c1da570a1d82ac555415c903b426cec18683c4d908d12b0d333823434c2fcce0811a3834d060811a3a,0xc083a426053e3021e22d630d196286276558b59a23c494205d9ccf8610a716b18176750b585d95c44a1071cc24aa021cca0217a9e82d6314]
set_option maxHeartbeats 0 in
theorem stopl5_14:stopL5 stopd5_14:=stopg5 (stoph 48 170 [0x13ef30b3ffbe7cf5c9ffdc4b02c8b32c0bc0542e9154b4d8287cd22c0b12c343524589a099691d03535e7f5f]) (by decide+kernel)
def stopd5_15:=stops 40 [0x843463841c69d20c1070699a41820e35211428f1c68d612f29f0872841cb9d2441072e90980e34b8d21c6971a624a3021c630217a9e23020e74910c083834d22,0x39830423a39820e0bf7492041c1a617e920453b7473041cf8a731478474730490e8e5081a617e72841ce1d20c10748708a041c17ee114539085a872fe087a092,0x1e11ce8e63ed1ce8e63ed1c5b041ca7a7a0490e8e40921d1e810748749215184907a041c1a721240d9083a42283923a41e81243a39820e2f7]
set_option maxHeartbeats 0 in
theorem stopl5_15:stopL5 stopd5_15:=stopg5 (stoph 55 177 [0x9645b16e5c97a5a166fea5a7416bcc50fe7f3fafa6bdff3f9f82f3f9f22e0b02d3eccb02c4b42d314a1a44b02c8b4e32a44e72965e729a29b28969]) (by decide+kernel)
def stopd5_16:=stops 40 [0x8e74659458de82e3ec870e8ce0c170e8ce7cb1f5504f05a98ef9237be38fa6b7494fceaa44b62127332a44b673072863d4398dbcf46318dbcf4631f2041ce906,0x9cda43a398a0e2f7399514a0e398304a3a39b2060ba338f060ba398304a2cae28b74571458e2b9f34715c5f618257060c8747620b8fc82e38bc2f95431c6d047,0x1831ce8e63c6e238e6c921d19c7a43a39906643a3b0dc643a3b0bee415c1ba3a41b41b321d1]
set_option maxHeartbeats 0 in
theorem stopl5_16:stopL5 stopd5_16:=stopg5 (stoph 22 189 [0x4b4b16e5b969f0582c0b5050d305e7d315225d68cae587eb]) (by decide+kernel)
def stopd5_17:=stops 4 [0x7cf1f449460ca708f1ce8ca1c362e8e6]
set_option maxHeartbeats 0 in
theorem stopl5_17:stopL5 stopd5_17:=stopg5 (stoph 8 192 [0x3381f32c0c4c94e9]) (by decide+kernel)
def stop_d_5:=((((stopd5_0++stopd5_1)++(stopd5_2++stopd5_3))++((stopd5_4++stopd5_5)++(stopd5_6++(stopd5_7++stopd5_8))))++(((stopd5_9++stopd5_10)++(stopd5_11++stopd5_12))++((stopd5_13++stopd5_14)++(stopd5_15++(stopd5_16++stopd5_17)))))
theorem stop_l_5:stopL5 stop_d_5:=(LA (LA (LA (LA stopl5_0 stopl5_1) (LA stopl5_2 stopl5_3)) (LA (LA stopl5_4 stopl5_5) (LA stopl5_6 (LA stopl5_7 stopl5_8)))) (LA (LA (LA stopl5_9 stopl5_10) (LA stopl5_11 stopl5_12)) (LA (LA stopl5_13 stopl5_14) (LA stopl5_15 (LA stopl5_16 stopl5_17)))))
def stop_x_5:=toC256 stop_d_5
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_5:684=stop_d_5.length:=by decide+kernel
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 105 105 684 0x7fffffff 0x80000000 (ofL [0x80000001,0x200000004,0x800000010,0x2000000040,0x8000000100,0x20000000400,0x80000001000,0x200000004000,0x800000010000,0x2000000040000,0x8000000100000,0x20000000400000,0x80000001000000,0x200000004000000,0x800000010000000,0x40000000,0x100000002]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nl:=684) (nx:=stop_x_5) hs stop_cfg stop_l_5 stop_n_5 rfl h
def stopd6_0:=stops 40 [0xe055aa38fe10a42657909c42bf806196e23a1e65ebec8fe1e61125d8668799762961e65e879ec2f9f5c7f0a50f32bc10798629ec09f54be7d30f32bdf443ccaf,0x58cfe0a9e57f0b853f00c329f84ab475bed8dfc3e14fc1814fc012a69dc8b8023b887004777004a9677709408eee009524eee008314eee008c1d9c0224ab0cd,0x21c3419fc3615c426aa257a718dfc055c8f105e047a2e]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 48 108 [0x82e58a658270388866172e413dad27289f52a349f44044e05884e92e9c7d]) (by decide+kernel)
def stopd6_1:=stops 40 [0x54bb127805f022a52f837e017c08dd4be444ba5f1025d2fa512e97c4bafbe5f12e86297d70dcca7e09ce55beef02af82a395e9ca37f00872b780e2b954c84caf,0xfc2a57eb2bca95fa4af2a50bf2f5f9c7f80f0224eb8039c1bc54ae09f20aba4faade827c8071c03e882ac976fca379babf195e6eafc257ca5572ec3b6015d295,0x1be48be7ed1be00e7477401c1a677401d20fc80382fc]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 66 114 [0x4e64a67dfd35a7344d389cba33a62093432c0b565f40b42fdf739189f73e7f44cfe881381624e50a74a2589d415df04e9]) (by decide+kernel)
def stopd6_2:=stops 40 [0x3724d0005695c0854cb5000847cec0423e18fc581be5d9000b012540160208b4a802c04912c00b01044b00020fd3b1602487e2c0410326808307e9f824e48be,0x8c1d9981043b330209d3bb302dc77025612fb30218d3b81040c7a0208abe7e06ff22ec10e597a40002e4950005c822d2a00092724b000209c92c00083fcee041,0x14acc2f812b597c1bf30be04ad25f6604ace7710cc08eecc09594eecc09584eecc0906ceccc0958ceccc0]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 76 120 [0xb12bd4df873d0446a34433e1b9a77e20677e2005a08b4a5ea4480fa06c4b34105244882b20a4101]) (by decide+kernel)
def stopd6_3:=stops 40 [0xb01049880c962a041266e800e5047700f478124c00117e9dc01415c001283b807a04d92601e81504b007a04912c000897cec0008a9cec01e810449007a041126,0x821aea800233950210190e0420254ee56d1fc117f95efde3f800a30477081822bc1461077000518ee7c25a5e8a2be2f413e10192c0499f1baa813e3740020933,0x4183152600082064900024c67024c20321ca810629aea9b12ea813635d502a86baa0410d5540]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 111 127 [0x9048e368a102c52129455bb6d141c28aca259a071385b4417faed1102cdf441f4df7d1dc4d02c525aa38836ed0ce23e8808fb9c451a21a77e2a8a1b9a77e2bbf,0x4b4910f9df825ad29b]) (by decide+kernel)
def stopd6_4:=stops 40 [0x340422a18fc04183c4fc0b104103268084060c549813610192610184b4ee1451018ee0420354498104101924041040649810db880c93180821019260421a20ee,0x341cd0418ee0a3041032680a31279dc20608ae1030518ee04123064d01127863b81268c6f2a0518de04f83062a680824c3062a680824e31f8d90063d81044019,0x541a41bca8a3431bca81060c54595020819141110418ee28d0c5f2a04103268a8126378214104a9dd10104a9dc08584254ee04ada5f020822e19]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 72 131 [0x116922c1aeb22cd18b1d7c0b12cd4e7a4302edacd02cd4fbe9a68166a12f3cefd3689b413bfb73c3b79e2218756ed1d7ddc53af9df9a3df9a9]) (by decide+kernel)
def stopd6_5:=stops 40 [0x9a020d80fc04103164d025c1040c9a06c05b020d80f6041035a4d0113097c14a0831dc701040c9a0214d2f81260c18a8b0208983228082260c9a2a11104190e,0x103096a6828a082064d010c7840c9a020818d22808206349a4204103229081040c9a0208197260082065c9a0c04103260301040c9a020d80f4081b01e808206c,0x4103784d08020819340c90410326808206dc9a4404103268082061874d01040c3e29a0f782081934041b2103268082061614d010c6840c9a0208187b53404]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 110 143 [0xf960685a45245a1618a434817858869a85ae8b142d2659a9f722e4b489b5a1c2c896b100d269dfdb9054d759a086290c536f7e0fa059a902c52290372c4372eb,0x1ef586910c521a6de7861a434d635d66d79e35a96e5]) (by decide+kernel)
def stopd6_6:=stops 40 [0x45f360c30e7b06cb60c7b020c4326f0f2820c6f173820c77020c42e6f10a820c6f020f92f8115597c55218b60455218f60410304ea6810a082064d01040ce134,0x3b800248212c00083bcec2950c5f149862f8115697c0830449f419a0831f452208be0c3ce5f06f862f81061073f0112897c60608be041886cfa0dd0418fa4ef0,0x219f3b400210d3b802b795e0010459dc0a83c3b4002a076000490ec000a91dc1620921f878108]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 65 187 [0x1933fb69e8223537e8469a1b034488058961916dca658685a96c58c1765e161f161e78640a44a192294295286a8be88875d618a43]) (by decide+kernel)
def stopd6_7:=stops 40 [0x29203b803640770004910258001044096001730477000422a7600041e2760588004912c0b10008225800a54af000836cee00ae2579768fe0011139dc00c14af,0xbc013395e0011329da00105a9dc30208af4401b1ce0098ca70540254ed3c0a81da0015248960b8822bd1000411258400119e006023ac0024017287100009021c,0x18495e00120f9da00bb4af001be5780042da768005b0ee0009074ed0008c1cee042de578a4822]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 74 193 [0x16cf4142e6957fae086e7de5f4f43d905d054a48e72dce1a5b98a99787d3c8b914867d36f3e9048891222d85f5670f413d]) (by decide+kernel)
def stopd6_8:=stops 40 [0x2258001041614b000218d0896000580fc00ae6578030d2bc0024213b40022293b813a2bc20c115e0049caf00082bced000871dc61600119e0087caf0008ddced,0xc000920b0a580010c6a44b002bb95c0010849cc0190239802ba95c0010409d4b000428208962200082268781043d0002082629200bc08224800104dc96008808,0x8de4e6003aa08e6159a4571e0418a7b0c0822f81240b93f00024813a960008504912c049022cfc000926e4b004404912]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 98 199 [0x8819fade7c0d2c068e03436700cfc019d80cdde81978726711befd04338dbcf819d8033700666b79f032f6737dd05040d03e80cac9cfc8befa281f00c9c9b404,0xb4f4407f17a27a06a6034f7a6e4b4f44f433]) (by decide+kernel)
def stopd6_9:=stops 40 [0x445676000433e76000df2f880004102950015b04670c88004670037d2b880558004951e8808ee00095e4ee149045f4a3c08f63c08584ee0008decce2550008ce,0x257b3b80020893a83340023a820c117c0049cbe0853c08ee447811ec08bb4be0008dfcec0008abcec003ea08ee000908cee00087ccee0061e57000460a77000,0xbe1cc0180239804a38092a00701244b001c04112c0008684ce1750008ce00afe57001f704770057d2b80]
set_option maxHeartbeats 0 in
theorem stopl6_9:stopL6 stopd6_9:=stopg6 (stoph 104 205 [0x1b1b3e201afadc9687b92d0945035b001a9920069e4a1206aecf81ad9206aef4dce06827be82f6d04f4db715a6fd34f4d2d361e868b3e93d49cf9be9a5a6fd34,0x2036719f2d13d03675be8]) (by decide+kernel)
def stopd6_10:=stops 40 [0x5820892000468ce8400119c0012e3a800c0475001808ee0180ae000b01dc02502b495000492d25800104b496000484a77005812b810bb95c20208ae0020208ee,0x21d3b00021e13b000230760004117250001045c960018082250006020896000580ec001301d800104c096220008224c001042c9604b8004112c0008218490006,0x82073a48006bc104490002083da960004104b52c0028a0822580010c7844b000208690c000821a4b210004110c84001044b0002]
set_option maxHeartbeats 0 in
theorem stopl6_10:stopL6 stopd6_10:=stopg6 (stoph 233 216 [0x4403770425477f5fc6de7c84aac86fd0411cc5ed73d42ffe88ad1003731bda006d6f44036f2f40dad915a212fd1fc37fefd0ff6827a2036b0bdf41c9e8923ebd,0xe3c06f61f40f0c80efc20776038b01db80ecc075e03ab234480e9c0746039f01cd80e5c0726efd0e41340e3c071643f86ff6fbf1dfc0e1c07061037f01bd87f3,0xb79f212a07fe03fb01fb8d03830909503f701f980fbc681c980fac681f380f8c28d100f7c203db01eb8d037f0840eec07a603bb0079e03cb01df80f1c681dd80,0xcc6cd44710042f0207f6042b021380f1cb7f0108c074e0107c0836f4105d9f1041301d18103c0816b79f040706cd03db01e980e1c0806103f7020180fdc07ae,0x5701]) (by decide+kernel)
def stopd6_11:=stops 40 [0xe12c00082784b080004112c001920822580010408b4b00067820896000413b248002841044900020830e960004107c52c1ef0008225800106c844b0002a4112c,0x84900023573b00024273b05c4115c009a411dc00aa4ae0008aa4ee000821d8001040b94b006404112c00082048a4888002089200041051d24007810449000208,0x20cc9d8001241994b000248592c09700092258092503b00116823b800cc95c0010cc9dc001180b94b080004612c0008c045a58001523096000460315240009b1,1]
set_option maxHeartbeats 0 in
theorem stopl6_11:stopL6 stopd6_11:=stopg6 (stoph 175 228 [0x19d6f3e67c242a08c6045f022d86de7ede7c115c020380ffc077e5bf92150453022780112c4854d04236f3e088e242a80443021f8ddbcf821d810dc67c0fbc91,0x811ad6f3e0906047f01db8cf9a21047b023b804731b8233811bd9010fc6c100c48540fcc07d603df01e780ecdbf81d78cf88d011ac48544022b82e5f501d5841,0x24dad3404935a092eb43d17a8124dee4468df8091e048b0df8090eae0215967c43404871adfa34433f69055167fd10844248543734efc490a88239]) (by decide+kernel)
def stopd6_12:=stops 40 [0x4b00024818a96001af04912c000920f6a580012412d4b000a2824896000431e912c000921aca58b0a001244b000224d3b000248b06960022d04912c0008664ec,0x92258001247096000493c258400024896000c904912c00092045a580033c1244b000249d92c01281244b00024830e960004907c52c1ef0009225800106ca4,0xa81d840002a09600054022d2c01281504b0152a07600054a8258001500c54b00021833b29502b81501373b00214823b8002481729600c809225800124d09622,0x540254ec3c]
set_option maxHeartbeats 0 in
theorem stopl6_12:stopL6 stopd6_12:=stopg6 (stoph 88 295 [0x16a7d491665a6df4afd0b4f46fc48917a90dcd3bf13dc968bd2bf535d7ec62a7d4fbea6bf4996daebf6be2ecb353e8d966a6baedaebf54bb6b352359aad]) (by decide+kernel)
def stopd6_13:=stops 40 [0x2a00119c00127d9dc880022c8700a458ee0008674ee000ae1cc0030c11cc01624ae004ae08ee000868cea018811d4031023b802c395c001500b94b110005412c,0x7000d96c77003810477007f3047700a425a770004fe277000443267001e504670aa822b800aa823b80023f939801318239800a2d23b8006c8c79dc00110b99c4,0x1fd411dc00ac4119c3d200119c001062848a4c00f020c5498604115c0060411dc0162c11dc013e411dc880026c93006c30e7]
set_option maxHeartbeats 0 in
theorem stopl6_13:stopL6 stopd6_13:=stopg6 (stoph 140 328 [0x2c1288153c58b08a10ca5ca20b957a8c14cf968802a78568bf868b14a242fe6cb18a1c282a5adb57b9042d1ca0465cf968bdb4333d5eaf40151c0a760150de89,0x2f6d10d85a3e2880ace1148fa20ace056302afb3e73d5249950e45ebd282ad8155cb3eb3e0aaecfa0154cbd05e815]) (by decide+kernel)
def stopd6_14:=stops 40 [0x242f39801a48239803fb823b80020d90b9439100041b28700049fa77000443675000dd0475000dd047700c948ee01490b4ee01490acee014861cee001b348ee,0x23b800258d3b80174823b80023833b000226d3b010b795c29208ae0029208ee0128f024980022673b800226b3b00022653b00021573384140023380027f93b80,0x18882398021a82398021995c0011599d80011179d8226001784a880898004950004ff677000486276000483a76067820953b8f0678]
set_option maxHeartbeats 0 in
theorem stopl6_14:stopL6 stopd6_14:=stopg6 (stoph 128 346 [0xda224821bed79f422a8b953157a60beaf520d7127db445fc2d2794722f6d1ca04c5cfe45e8969b2c4b2895414525a45122521694e5a054a42fe2bd4da9b7227d,0x7a25a6969e881b042d0412f4dfa09e9b9fa255ed22]) (by decide+kernel)
def stopd6_15:=stops 40 [0x1dc00e1c11dc0074c11dc40064048710000b421c0079cae001be5700041be77000420e7600042da760004872770004ffa771000086e52a3850008ce4370008ce,0x87cee0008ddcec00090f4ec00090ecee00612570004612770004b1e76000483e76643c08ee4400f024980137823b80022ed3b80027017287220009c21c00bac1,0x10939dc0010439d80010579d8007e411dc0012c99d80012c89d990104a9dc71600119c61600119c00e2411dc0087cae0008]
set_option maxHeartbeats 0 in
theorem stopl6_15:stopL6 stopd6_15:=stopg6 (stoph 132 359 [0xd0b4107cabdf46d13d05eda09e9a25e7d34cb5fa74bc4b9f5e9e299f112512aa28297a80bf44b4148a1582bfa28b229689557057a6d7f4825a9f4569bf4d3d34,0x492abd1241049f57a6e7c445d7d034112bffa297ff47]) (by decide+kernel)
def stopd6_16:=stops 40 [0x478004770005a02e50e0056e08ee003fa08ee0008ad4ec00088c4ec003f608ee0009654ee04e8ae0830457000830477220190121c0010dd9dc02415c0049cae,0x3c11cc0110411cc00d9c11dc01674ae000966cec0009664ec0071a08ee00095ccee00090fcee0061a57000461a770004b2e76000484276000428275047800475,0x83ecb51270992f8d74117c1be1325f2d0822f9102081329a0de820c53d813ff97c37a0821e80967c21f800e]
set_option maxHeartbeats 0 in
theorem stopl6_16:stopL6 stopd6_16:=stopg6 (stoph 121 322 [0xcaf7d15e8ad1402ed8437d05af2fe0b0e40ab605d702e993173f9ca77d502a392bd4c505b702e78172dea72894e5cfe440b9640b665782a597f0543251e9559f,0x364254d04cffa0bce5ffdce8179d9ff47d3bf13d1569a841e8ab44392b68bdf413d3416fc0b760051f24280b9e05e302b98177c0a364a5]) (by decide+kernel)
def stopd6_17:=stops 40 [0xed04202d4ee0488657828032bd13610739318829c3b46f0469e57a20410424b0810833c6021075c00882bc11a6883b4107d88394c14415e0867c41da3aa20a7,0xec295b15e14a0821da73017a08204d9f81be809f0430a5ec028fed83c4bd0439e5a893882bc1057883b410e1077024452bc37c415e085b441da4ce20af044ca2,0x1a8822bc99ed1763015a3e41041a53f09c580235c63004799c2672]
set_option maxHeartbeats 0 in
theorem stopl6_17:stopL6 stopd6_17:=stopg6 (stoph 71 192 [0xdac27bdbb6d5c504171a206be05f302f98d140636031309268219ff75f05ef02f58f7d42bffbe9efb682f7b3bb8da3c2fa6be0bd6cf9fb7edbf5e97d1124df53,0xf40]) (by decide+kernel)
def stopd6_18:=stops 40 [0x6a63f82081667e02082367e02082327a02084e67a024472f860213b3ac6070823ac64039763010759f43012d19f4084ecaf041d65f600912dc78f015e6a380af,0xfc0580244f5440b01eb804b4bd145c05e821e3c0769a882c076828d80fc1980b91980bd1e30980ed046b01bb0816037412ec07c8c0580f9043c610ed041071ec,0x44301044c460708208948d78c04113118082075a701c20821da30104ec988c04b8f904103ac]
set_option maxHeartbeats 0 in
theorem stopl6_18:stopL6 stopd6_18:=stopg6 (stoph 103 148 [0x80c0e00e3c0c0605fb1ac4b19ac4a071605ff02fd809bde81c3809ac80e0c04ce1037f0131a318940dec04be1025b7a187e2104220fe82fb93f5fdb53ee74c2d,0xf030380a1c0c3e061b31281e38383018d1027f030b98940efc0c2600eec04f605ff1a2076ece0c1e03b30074e3440e8c0be602770305b381cb809cc681cbbbfc,0x3158189deec4a0c4603c]) (by decide+kernel)
def stopd6_19:=stops 40 [0x220410d22a0820cd9f908104ec8ac24ed086ec21af041115840820d3a390811a3741041a73f110208b931046971b208d2e3e41041d15c9c0234b8dd0410744fc,0x1086cf90dd0410f90468a5e8f482086a821df2d41041df3d411f997a08210c9ba3ca0821ba5ce0821da08d4cbd041085cdd2150410dd0410d7645410419b348e,0x83ce5e86f842f410a197a08207f9f827a0821f808d5421ea0820c49e820a0821aa08fdcbd047ea5ea2041b2111504]
set_option maxHeartbeats 0 in
theorem stopl6_19:stopL6 stopd6_19:=stopg6 (stoph 132 162 [0xaac080e064b031b87d83198191c08060c440ffc0c860d20c7e03fb0710c0fdc912dd5428319818ec07be03db1a9038319818dc20c5e063301eb920317803d324,0x96c1832b810dc059ece019980b2c6c010cc6820215b380ca61063f2061b0213aa14042301618107c057e041b015d80adc082e041301598103c055e064f020580,0x118c05d6a05045f0173a814116c05c61ce20089e0663060c9606430309907f40a008963410111c05b60443016b8ce032d8197c087e043b016981]) (by decide+kernel)
def stopd6_20:=stops 40 [0xbbc115e09694af8091dca54217a52610bd041036cfc0410224f90cd0410f91a90410fc1630410e50920b5041071e80820e3d41042753d03941043d110208e115,0xe1ba31e5d9c08c79770223db621727c855b13e24e589f44d8b1ae8815c35db08d97d8a03cbb6501a5b820c778774058de1be60bd044a65ead3823076177822b8,0x1b2d696e2c2b5657ad48c695e0a04caf6c4324f8f2b627cb9db15]
set_option maxHeartbeats 0 in
theorem stopl6_20:stopL6 stopd6_20:=stopg6 (stoph 109 281 [0x3f0677670673177503661d406270237b3867d40fc066701832f8191c818ec0c46060f07f6cc3a8337819ad9f1f8602f5a9163fb79c0cce6fb15b8671b70199c9,0x67b033dbdf45d741d054b07688d0f4048f0245812dcf9fd56da2db28e70e396e16416e96de7101fb30eb6e0c560]) (by decide+kernel)
def stopd6_21:=stops 40 [0x29db04396ad8716cd8716e89b3835e0747f6c20e5ec0db62dc415b12eda064bd6c34e5f40bb62bc1361c7b220d96c6bb621b2ec375b17702a3f8f4b625d6b477,0x10b53f0114c85a9f80836471bd04a2fa20dd046d86e86f9761ba085b4f925504f0cf1594232be08c6f8211fc754314b781f1fdb06d97cd8224bb0cd6c5d8b1b6,0x2210457110822bc128097a082d45bcee0416a626770239]
set_option maxHeartbeats 0 in
theorem stopl6_21:stopL6 stopd6_21:=stopg6 (stoph 75 415 [0x2139fcf9e21402cf56baa4352c0be2cb70362cf2d314a9d8c58e5f58bf4338bd33dba422d2b6a3d6b4c5362b6f3db8976da89500bcfce25a0d328a91773e4]) (by decide+kernel)
def stopd6_22:=stops 40 [0x7f04f0224eb1a904f0ee048965f0210d0953b810e706f4158ee40109c9bc1bfa09f04a125e820ff5af3f056c13c33cdf5e15f0523b89e8278774138fe09124af,0x8a5a3cc294a15f28e143cce14a87a95cd829d6c477041b689e7e0244d2bc494115c24a08af1270bf2f8128597a0873a3b810e0d33b810958e3f010608e3f20b4,0x2918b62810b1ea50d12f08a12e51716630a16630a16f2]
set_option maxHeartbeats 0 in
theorem stopl6_22:stopL6 stopd6_22:=stopg6 (stoph 83 359 [0xadd901acdedb8806af033bb3f9c0f80d2606736705c301f01a3c0cde5fc1a9daf8345819ac7a0d5677c1a9c20337ebe9a03438199ce80d4640b4e01a8c9f7d3d,0x1adc0d86b7bf7fe0d7611ff888ee0d7e1035d838bbdba1772dc1]) (by decide+kernel)
def stopd6_23:=stops 40 [0x9f29d8d709f9450d709f282ba6e84f941c6f111942bc27ca6835c27c53c9f282ba5e8a798a93e6be50af4450b1ae5046cbe282325b1729429c5e4a14e4d250b7,0xb50e5285b2228e0d7282965e9029a0d75b31fe21478739423329c6aca14e5055c97105284b942bb2d46fca16a5053fb1af28a0a79ae88a0a79ae13e44650cf0,0xa05796a50716c3f250b708528f0e71f5285b941f32dca15e96a3825]
set_option maxHeartbeats 0 in
theorem stopl6_23:stopL6 stopd6_23:=stopg6 (stoph 73 433 [0xeb5d54b7fec583be9aeb77b72d344722b70e68db897fe837d896abd4441c823bfb77f6074af6ee941fb4efec0314bd8710f6ea754d]) (by decide+kernel)
def stopd6_24:=stops 40 [0xa1ae520bcb72373850f3283424b8ba9425cac4a12e3d250975b51fca08e97a5036cbe281125d866942ec7f4a16e3f650b72846a538b19429ca0dd96e5021cb5,0x91b9435ca41c92f06e5097287265a84f942c6bc1a942dca41996e5046cb62834659e22859e2285bd2285b04f94b46b91b94b479c18942dca5829c294a14e13e7,0x28b6e5391b945b739cd7ca14e46e6be50e72372829e6b84f]
set_option maxHeartbeats 0 in
theorem stopl6_24:stopL6 stopd6_24:=stopg6 (stoph 86 436 [0x373fb06eb2b357777f6ee0dd611040eefec4483f1ffa017fe1c0e856d703e7b6a855df3aa15013440dce1dc1b9c9dc5070e0828427d8a746dbfb057aa02ffc]) (by decide+kernel)
def stopd6_25:=stops 40 [0xac27942dc214a1b09cf10a1b09cf09a509784b284bc24942dca42396e5211497843284b948412ce0fca1668a250b52829e62a6b84f9431535e0f4a12f0765097,0xc6b84fc4286b84f9415d35427ca0ae9ae13e502bcd509f2838d628b72539119429c27c214a1ae50bc4b709f28e0d709f0c9286b84f8a792e13e5053cd7282ba5,0xa0a7f835c81414f35d6eca16f0a650b709f28b726384f9119431c27c88ca1ae13e50bc4d709f851286b84f94d]
set_option maxHeartbeats 0 in
theorem stopl6_25:stopL6 stopd6_25:=stopg6 (stoph 99 443 [0xb2bf627feb8d5dd3581625a436ffd0715aa87041d3ff5d6a9f2dff835d66dbfb05a2aef58db905bff053bfb03c96805ff897fe281ff8bb8fb0112dc44143ff1,0x1d232b23ff35dd]) (by decide+kernel)
def stopd6_26:=stops 40 [0x2de17ca16f0ba50b7285825a9414b2d4a2d996f0b650b7859285b9028102798ad9425c644a12e50afcb5283265a900ab2879c2b942dca42a8a79aeb765053cd7,0xb511fa97157a86157aa55a3af57c29f53029f50d091e2eba88fd411255866ea2af5522b87dca16eb6a50b7285865a9411d2d4a06d96c50224b30cd2859c3094,0x10c637ea8c5722d410e7d410b1dba8d11f]
set_option maxHeartbeats 0 in
theorem stopl6_26:stopL6 stopd6_26:=stopg6 (stoph 76 444 [0x3ed039593ac9549cba42209f3e417fe1d5da80bffc9edff87fc1c9d9c5225e712adfb4285ff87c82ffc7fe9dfdaf684d0d0d05dc59c3a]) (by decide+kernel)
def stopd6_27:=stops 40 [0xe14f887fcab1ff34478c1ff2af54359570d3a8ab8671bf504395ba82bcadd438ae21ab419f0ca37ea15723c417511e8b51633f55c29f506194fa868cabd588ab,0x34261145f0528614770a68a2f950888614872a0c2ba291c550da18de1110c28ee0c2ba28fc549851bc10a28254ee8828254ee1cd0c28ee129245f14d922f87fe,0xa586147e14d862f8944517c60628be0f9145f1558a2f82062c29]
set_option maxHeartbeats 0 in
theorem stopl6_27:stopL6 stopd6_27:=stopg6 (stoph 43 458 [0x17ea43f4334348ab8841a0a7ce09d5b9ea75c6a977cb44433170a9ea]) (by decide+kernel)
def stopd6_28:=stops 40 [0x519c32200519c0064c51d800d94ae201560052547a20a3b8524517d28f0a3d800a109398032147308e86147e1568a2f832de97c1850449f419a1851f452228be,0xa28ec00b82570014112750668014750418a2f8009497c10a7851dc88f0a3d800fa8a3b800a1f33b802df95c00515e9d80070451d800a6cbe20005040a540056c,0x5ec389dc002f61bcee0017a58ee0970017a7705ed02b85642f4ae00702f4ee003ee28ee0058628ec0023]
set_option maxHeartbeats 0 in
theorem stopl6_28:stopL6 stopd6_28:=stopg6 (stoph 83 459 [0x3ff1f075308d074f7a0e964210d01d1c21a00e8634f7391f3d00b073f47c8fa01cedbf839fbd073b7a6da7b9c3440e6e347d3d10868680e6ef45bf9e81a1689]) (by decide+kernel)
def stopd6_29:=stops 40 [0x385d400a3382f4c5cae0017a17277640bd2b80640bd3b8005ee83b91000bd3b8005eb83b88000bd3b82f422cae0017a1167708985e95c02505e9dc002f61ccee,0xa33a1001467005c28ea003051d40060a3b804ab4292a0084a28ee142ee570808a2b800808a3b800af873006028e60128e0a4a801c48292c00705544b000d08a3,0x146f66712a80146700146f273001d514730022d14770b88a2b840c515c009a451dc880041493000858525800d0]
set_option maxHeartbeats 0 in
theorem stopl6_29:stopL6 stopd6_29:=stopg6 (stoph 123 469 [0x914e7d9ca897bf9ea19ca87a3e892226b9e8fa923e225baa6848b92d07d3444a1553d3d049a81f5285c169126a3d8fa5566d7eaac4b35209a7a6c4fb1f0dfb1f,0x3d41a258bee4342d0b77f52c3d616a7a68]) (by decide+kernel)
def stopd6_30:=stops 40 [0xa49800a15733841400a33800a2bb3b000df8a3b11002c290e0033a28ee017051cc0030c51cc0095c51dc0068c51d40310a3a80621477002c284dd2c0085228ee,0x3111473004351473002b314760022f1476005212b844c00af0951011300292a00a3e570678a0953b8f0678a3b801748a3b850b795c29228ae0029228ee0128f0,0x3871477002c114760014b1476001d31477100190521c4000ad0870029b2b800a4393b880014372951c280146721b80146700]
set_option maxHeartbeats 0 in
theorem stopl6_30:stopL6 stopd6_30:=stopg6 (stoph 100 292 [0xfa07b71a3e9e9e869e868fa1a03db83d23e81ecc0eae8f83d9bddfc1ebd1f3d34cf9935f4d106dd4d3d034b441eac1a00f460074f00f4edfc074b1e9ea07a324,0x28ffa11f103b181d6c00f76075f207bb1b75075b088]) (by decide+kernel)
def stopd6_31:=stops 40 [0x54ee38b0028ce30b0028ce0071228ee00a4657001487677008752bb21e1477220078524c009bc51dc0050d89d80114c51d8005380b943910014e10e005d628ee,0x50478014770015a02e50e0056e28ee003fa28ee003f628ee14e8ae0831457000831477220190521c0050dd9dc0021c51d8002bc51d8004a4ae003f228eec8282,0xe3c51cc0110451cc00d9c51dc021e4ae0071a28ee00b8628ec004b228ec00290fcee010ee5700142827504780147]
set_option maxHeartbeats 0 in
theorem stopl6_31:stopL6 stopd6_31:=stopg6 (stoph 118 495 [0x5499f696a78a80a3969f40b3c5405c9eb5954898b92d078a94efe96d7542254adfd2d6540bf5035950f47d4fa689b6825eff5fa25a77f12a5e43deb6fd0d0489,0x7a8d470bea0f59da8b6953a5013472e4b8f865a4e94f95243a55e87a6d96d9577f28]) (by decide+kernel)
def stopd6_32:=stops 40 [0x477081c61477041c28f6129085b8c0e114758c2c28f9181d628fa191025d8758a2f8c66d1770fe378aa8a2ba1f46f5271de1ec77386325d9c8c28fc09b1550fc,0xf90139146f105c527c81b297627a29e1dc44228ae88d1bc2d450b79dc16a62628ee31988b2bcc66224af1292c4f8e48ef8a21cbb8851de20c772ef14574624f1,0x223c7f14f0224eb1a914f0ee44b145f0e14e0de129704]
set_option maxHeartbeats 0 in
theorem stopl6_32:stopL6 stopd6_32:=stopg6 (stoph 82 380 [0x80f7a101677ce9efe0f5646c201c10061081e9d9c0fc344f7380d863d347fb4072b67881e6c0ffe06bf05c1e4c8cd41aedefa0fa206847c07fb210d106b77a9,0x3698072f27f44e0d9e07bf2073728fe7]) (by decide+kernel)
def stopd6_33:=stops 40 [0xbd4020344ee5820344ee1b31055801b32ae25c6f0ed245706d9b18a3f0494515d12a378e14e8ee1c1a628ee1c2a41f8382fc51f825312657894c4895e25320bd,0xbd208391246854c916a4160824952c082092585f23891bcb8e3f9cac42be27c7f89d1fc657617d1363f86884497619a1a25d86888397bb0344be8991fc3443c4,0x1c48ee01b091dc29248af44002124942200c4934541091aa39648]
set_option maxHeartbeats 0 in
theorem stopl6_33:stopL6 stopd6_33:=stopg6 (stoph 76 503 [0x1046081f2cfc7e182433552d87042ab8d6d5027c475d4eb615f4b9be89a09ab8b2cb6e47f3db9a10267e5081b7b00a102e0813412c22cd2bba737f68aa99bf89,0x103e0fd733e]) (by decide+kernel)
def stopd6_34:=stops 40 [0xc92f4414212354614917a39e48b52291048ee1c2091dc88a48afd82091dc88648af441041249482010490e08804124b05cc4123b83ec4123943ec916a10648af,0xc247e100e3247d224922bc884915fb09183f094c917a11734bd0848224f90cd0848f91630848e5083891e8107123d422e596a88212708a921432f426c247e045,0x494915e3893a3b87069923b84ac7123f03047123f093c0893ac712706f1cbec247e13be]
set_option maxHeartbeats 0 in
theorem stopl6_34:stopL6 stopd6_34:=stopg6 (stoph 78 520 [0x7ccbd7ddf666a85ba92f9da6ab5d51a6aa5aea866722d2b6d7d6b0333dc0a89665db68eb9f5c70aa357548d6553595041c031040bd7d36da1a8909aab828139f,0x979c8b0fe]) (by decide+kernel)
def stopd6_35:=stops 40 [0x2c4c20321cb1308b9b6b028c4064a963e10774518be30e649b8a117ee10194f8880cab20334478c2032ac806e14e40388ab20134479008c2ac616297689a48af,0xe29c3f4be8a51fc82031b36d60834679e13d2bc80059a10b3cb033ceb00b3f1dc2e2b0af00b231dc0161a33c02c5077004e92bd60c5976b02080c93080c1fa77,0x63ab8bb1858e5d88687e97d1563f8bc87e95f183f4be0fd8a92b]
set_option maxHeartbeats 0 in
theorem stopl6_35:stopL6 stopd6_35:=stopg6 (stoph 29 527 [0xf4157197aa53a0a40938f5050245c1]) (by decide+kernel)
def stopd6_36:=stops 40 [0xf8a88cf97a2a221a5f4568a895e2a370b51791512bc546317c2a2689d20b04e4db20186b0d31d78c5b081ac8c772c1432ec816397668b1c9f8458e4fac34b8db,0xe90ed0a311f2ec47df17b16a3f881c60f73b89e6e14e4f2688f1218b32bc48573caf121b85389086194f16237890c62b8484d11eb9e3f91c9a25ee1cd96b15e3,0xa9962d454eb16a3047cbb3ef1bc01f795e0054ca70023]
set_option maxHeartbeats 0 in
theorem stopl6_36:stopL6 stopd6_36:=stopg6 (stoph 54 121 [0x808430660705e82247c139044291377771408440a10448332db67f0]) (by decide+kernel)
def stopd6_37:=stops 40 [0x3ac028e477001cb2bc80041c90a1cb0c5b851a6e46dc5c8fe40c7cab5d331f29c54e2dc975d115325c60a99662a663e53ae888f8a99ae3047c54cf32023e58d9,0xfcc2f657660892ac3373156bae3fe6a4570a68ffb0b24be19c8d1b639717a578e59a27c60e5976022ecaf018b91d603f723b802ea95e013acaf01c8d19e00672,0x198615799415d982b4ae8bf1bf33029f30d091e2eb988]
set_option maxHeartbeats 0 in
theorem stopl6_37:stopL6 stopd6_37:=stopg6 (stoph 67 528 [0x2e36cf4f4047316477f41f4148196aa453488cad6df32b2201c8b20bbc78921c47755c77778f2cc]) (by decide+kernel)
def stopd6_38:=stops 40 [0x873a5f5c20529f110295640a688f1840a55e68c32ae30731579b615d9855c8f105cc47e65d72bf35c29f30cb95d9868cabcd88abcdf8aecc688f85988fccb8ab,0x517db056b017d2d7d1a5c69fa181c2112301e86c4e70e5a057fa3d40e701e82b4eef420257e25db2ed76c7f181c330eb18bb25daec8fe1db30ae8c71be3146f9,0x3b360ad603b25a8bec6495ac85f4b]
set_option maxHeartbeats 0 in
theorem stopl6_38:stopL6 stopd6_38:=stopg6 (stoph 52 108 [0x8e608239c505ddd30440d102048770403e83307220e20f4]) (by decide+kernel)
def stopd6_39:=stops 40 [0x40d17d520693e2221a257c688fe39a1a257c678fabbe22e4faeea626c6cd4a431d6366989b1b30932e46cc45cbb1b30932f63346f32160538ecc6595ac8764b5,0xb424c2200c9a09f849863f1508884999ea824c574dd547024cdd5412638de5412620cf5412611a6f1c0a30933e4a745f29d4c4f94e8fea8444344cf5438344de,0xf9154bd38146f8f9542221ce67aa1c1ce6f2a29d27d785f17a3024cb9181265e849d82]
set_option maxHeartbeats 0 in
theorem stopl6_39:stopL6 stopd6_39:=stopg6 (stoph 67 531 [0xee205b77512dbbabbd6ee90e2ee811ffbff771df04177110f63a058ea77f69f63a3ec74453eeb8f502d3e2ee90e2eeee035c]) (by decide+kernel)
def stopd6_40:=stops 40 [0x7aa7c2ba6eaa08f8d55471f1baa9f0e37953e1067aa0f927d513d91e222f8af7c2ba5eaa08f8f55411af8de0822ef8f53822ef8f95e57c5eaf188b97639af8af,0x16378038f8ed8d51bc9ed015e11f200c9a469862f84fdf063f09ed0063b8e267c6e991a67c6ea67c20cf4cbce4793da623caad313e646f8bd27b4c57aa1117c6,0xe307c7a9c7de0f92071f1f2f826cbd391ae5e9c7c20ed7c8041dc8]
set_option maxHeartbeats 0 in
theorem stopl6_40:stopL6 stopd6_40:=stopg6 (stoph 75 536 [0x77adb3aa7d340b4e160fe6bbe70f739bfc4eee21a5a168162717748176c4b00eee29138cd54352ee844e696816274effb6181aee217]) (by decide+kernel)
def stopd6_41:=stops 40 [0xc5ec6d8fef8224bb0cd7c5d91ebe2f452df17afb617d1b23f992be2f48edf17a386f8bd64f8b57c40e5e8edbe2f5f582b4e3eb0769c0a57c769c7df0f560f8b5,0x8d29771be37800a3b4758e6840c73a62ff23c735311e1469ad1b614698419e0028d319e39a98319f1ba989f5eb1ec28d7acbb4cbd24e9c9a627428ce4cb911d7,0x1c4c22e6da2ba611736c02611733c62d313f1c23f851]
set_option maxHeartbeats 0 in
theorem stopl6_41:stopL6 stopd6_41:=stopg6 (stoph 45 544 [0x3b889acd54ce9f340f9aee2ee29dc1171ea270b8971b7e9968586fa25bba44bf5236ed]) (by decide+kernel)
def stopd6_42:=stops 40 [0x6bea3f860890953ae22609533c214f0639cf440c739e4018f65478978e71fd315693e2ca997cccf8e517e38c6f4cbe24daf7a626d32f693a8a2989d089845cd7,0x1031ce1030ae9eaa82062c8aaa0880322ca845431bca84fc31bc81e18af5401006439322c91e222988f541131aea8c8c9f5401319e22298319f1d22f84484a95,0x2a0818575155429a4faa0838322ca870674872a0c10c6f2a40f0c67aa0038321c222]
set_option maxHeartbeats 0 in
theorem stopl6_42:stopL6 stopd6_42:=stopg6 (stoph 72 546 [0xbff656b45b2b50e4b77c3e05817ed21f65ebeca2f39b11cf0c392c31d7f5fb4df607fd886ccd404f61f1ae566aa09c0f87c0b48665a1f0f6082096a]) (by decide+kernel)
def stopd6_43:=stops 40 [0x8406a883a60db0c6f26d818de4c23618de54c89708bee4baa08b8d3543021a6bee2faa0820c7540051cc75400f18ea805431d5000863aa1250c67aa111081907,0x88f6098978ed17c5ed313e9847433c02608b33c0067a633c026dc67808898cf0098419c989449f3034c4fa626127c29530633d30a693f1d69831bc9832fc9bc9,0xa4989ea4989f4cb89b18989b8ef17c2b5313e9ac11e14a9]
set_option maxHeartbeats 0 in
theorem stopl6_43:stopL6 stopd6_43:=stopg6 (stoph 73 539 [0x8b505a29f10c6d48505b6a770d0445905089fc5066096821139a5a0449ad0521ccae466eb6887d8cafb4bff]) (by decide+kernel)
def stopd6_44:=stops 40 [0x984af1010c578014d2bc0200c17287003c80324c400200c87000880324c0045431dc0036c31dc00ab4af0018224eb0cd0018eb0ff4c4fc788be27a989f649897,0x984544063b8d3440639c0061413ac23c0063af21e0c738023f0c770045b2bc06c0c770018b2bcf0678639c007c95e0046c31dc00aacaf1710c53800818b24a00,0x1884063aff080c772fd882bcd3c314e104062c92d60820324a15a2031dc29a20af08804064]
set_option maxHeartbeats 0 in
theorem stopl6_44:stopL6 stopd6_44:=stopg6 (stoph 51 546 [0x10451867aa6ebe114e08a36becfd4227c83e853844f83e9d37954112e089b19d07c08931687c226c29c3e9c225c1f14f049ca352]) (by decide+kernel)
def stopd6_45:=stops 40 [0xc8b420880322c110065c990c0880326430a1031ec4045431bc22a8ba18f61150818f618b404f8c2862dc2060f13d44fce7c31ec27e1031e827e1031ec1f220af,0xb45f0c5b852840c738a6d42dc20a696e29b60af0a514d2bc537e16ec0534b70a52092bc827e16f1e62f8c5a00c6f1ce862f99200c7b2fea02f901d097c402200,0x15a19184f60ed0c571c0ed0c770aa862bc37cb073852b00c7386b1e0eb201ac1d67062cb]
set_option maxHeartbeats 0 in
theorem stopl6_45:stopL6 stopd6_45:=stopg6 (stoph 73 553 [0x712c8b0b4d02d0b77e2d083be58941e5a0815244ffb8979081556cc57233351dd208ba2e85a90c3766bef3fe4342c3dfe20188690d]) (by decide+kernel)
def stopd6_46:=stops 40 [0xc7b040c59726218d2e34c31a5c798634b8d7181c2103246302062c988c087e279870840c738c0cb8f30818b05da68a02062c9a0c0e10c758c3f12ec9863d4af,0x4a25b900818b22a102cc31ea103e4b5081f218f5081f25b8411b0c7b7e0818f4fc1031ea105a497082d268d7082d25bc20834e19168410316456106346b841a7,0x206d863d82060893cc3342063cca44216e2961031ea108fc31ec1030839ea1850cb709b031ec1062cb708]
set_option maxHeartbeats 0 in
theorem stopl6_46:stopL6 stopd6_46:=stopg6 (stoph 113 533 [0xb5f68310c56ea86ffdff8611ae0e970a86ffdc5a846985c6a1c716a2119e716a2b95573aae959ff317397dc232ceebad576a99d77a8463830c230c9f1c9aa5dc,0x7508f32bd508f30611de0c23bc11ae08d304658229c113608c704618086704758239c061843383c92b0150c0c38451ad6fea0b65434238c11be0e11b6108cf2d,0xabd73ab150566a256abee11ee3dd5ba845595daab]) (by decide+kernel)
def stopd6_47:=stops 40 [0x7f52f1fc330097d1fe3f9d1ec0c7b13b862fa3f47f8fb1fe3e45f8f71fc62cb13e1918cbe201f24f87ca9695e1f2a5657e25ff2ed7fc7f8821618ee11d0818f5,0x77a43b023c0083ac674415e002cc41dc2119caf018841d603f083b800bf963b4007d94f8a414bb192065d8c10558c2cb2ed4c47f0db4650c7b063a52fa404,0x1de74e73000ef0fb3980077963b00077d63b00077d03b]
set_option maxHeartbeats 0 in
theorem stopl6_47:stopL6 stopd6_47:=stopg6 (stoph 71 574 [0x6d704d0cc4e4b411b93d11b0df7d8e620590442bf541f7abef5040b1e4aa62589a62669722c332d0b770fa9626980aa4]) (by decide+kernel)
def stopd6_48:=stops 40 [0x81caf1d3404f9000802050b001c680ee00c0a57900ab00810b0073a57806032bc23c0083a800ce883b805c107300c420ea008d657001068ce003041d4011a4ae,0xcf5001071ec10a7821ce7a20439cf042c7a80bc10b24a00d6e33c0443467c23c4ba221d2dcf0c2cc02809d3b80042a83b8028dc770088a0ee4111fd204d97a01,0xf462d8f462dc008e843b4019395e0020449d619a0021d610610b7001021]
set_option maxHeartbeats 0 in
theorem stopl6_48:stopL6 stopd6_48:=stopg6 (stoph 80 575 [0x667a1e8204b42e9510b4a45d74aa42d75ae70dfbae74f4a75d6a9d76ad76c3e199ea4e17037dac4d016921717b2e24bb87a2f47d88d0f4d]) (by decide+kernel)
def stopd6_49:=stops 40 [0xa3fa4d85f1048102758c9a42b5207195c7f63fc424d2bc965217a11e90bb0023a90ed00a9e578048112758668048758060b2bc0061ce39c23c006b9d601824af,0x4b74478b1ae6d63f8029f2bc8055802c85a219d27c80ce93e02e6e39c07edc770089f8ee01f9834ee1d40be227a057a21832dd0047f4810e5e9ff8fe90717c7f,0x8000e33ac030795c7870caf0048253a018fe782d]
set_option maxHeartbeats 0 in
theorem stopl6_49:stopL6 stopd6_49:=stopg6 (stoph 61 348 [0x41206f4072261c4244c0121ecf6887a938491bda092309a744aa5c4123e36ee2f4247c9dc5ea621f61115089aace2749]) (by decide+kernel)
def stopd6_50:=stops 40 [0x3c75806192b8030b95c00434c3cee00c2a5704780bc758046f2b8023795e80a3f9e6132bc023695c011b4af15b3c479e0e32b88000e33a800719b69dc01844ae,0x4ae008e257802cd29c030f95c01874ae4071fca5c21cbd2971fcf04495647a78af1a93c579e4132dcf05796a78716c78716e11e78bb61b3c57803c1127586680,0x9e257801cf29c0040f13b42c40283b8031095c011c]
set_option maxHeartbeats 0 in
theorem stopl6_50:stopL6 stopd6_50:=stopg6 (stoph 90 585 [0x31150444c4d50a702d26396e77a6a21ea3d0cc4e85a72fa2ae754c333d014ffd6da7b6274e093fa16847053da670567f4732d0ccb5214e458162485cd1f4]) (by decide+kernel)
def stopd6_51:=stops 40 [0x42c0188a039c0159a03b48089804085804732bc027a95e0102e3ac00c4075805080ee0030a57800ad40770017b4077006232bc027995e16211e00cb0b1c878cf,0x949225820290af0093e1ce20350af17138578045f2bc01c8c77080842bc01c5077004813676802cf2ac5d401c32c00bdb129dc00e35019e0074d019e400201b9,0x405814e202c0af00c3e1ce2efe0ab202ee558061d8e30030ab3c7281da00e24ec94803]
set_option maxHeartbeats 0 in
theorem stopl6_51:stopL6 stopd6_51:=stopg6 (stoph 93 195 [0x13a049eb85c7da4085c4d3d093b17f451f03670126e2e0499809371683c593093721024cc5a6d385c0d8c0497bd092f67c530cc156f848192139f04890fd7127,0x1b4e170da745c5642d7]) (by decide+kernel)
def stopd6_52:=stops 40 [0xda01044af0121a538808de20321657880c8495e20228e579e1012be41c6ff82ee53880fc29c03029fe0bb95e203f0af00c059cc727100c0c7003181c6c05dca7,0x3141d4006283b80137da3ac048895e0251eb491801968eb00a2d1dc018a4ae0015ba0ee0015b40ec00902b4ec0015ac4e77000ad90f3b80056a309dc0120569,0x2809d92600a02164b00283467005068ee8401419d080283b80285c750050b8ee0]
set_option maxHeartbeats 0 in
theorem stopl6_52:stopL6 stopd6_52:=stopg6 (stoph 84 590 [0x16c591665e7fd4881102d2205fbed7e8912edf52295d6be885a7a8b89f4496f381b4e8b8e61759c105ec146509cd2d2e47da088d]) (by decide+kernel)
def stopd6_53:=stops 40 [0x140a39cc00f2839802870770051e0ee200141dc0032541dc0140459dc0033d41dc0143179dcc5a0141dc0143159dc00c7541dc014163b825c0283b9100501126,0x6589a842bc00c09d9230030d19e0062e3ad10008176930008582ed2c00682ecce84002ecce84002ecee00b82ecea00302ecea00302ecee00a02e4ee019141dc0,0x6163ac00c0eb3ac4d46f0033b1c6003acaf440060448c609a843ac00c0859290030d1960061a3ae10018]
set_option maxHeartbeats 0 in
theorem stopl6_53:stopL6 stopd6_53:=stopg6 (stoph 123 597 [0x2659ea04c784262d9f098704bfb7f3d4130e0f47d09877a209830812feae7a3e84bd8097704b985dc73e12deb612d6f6de7ecbf7d096721b79f0963084afb3e9,0x84d7826ac133e09a72c5509a32709932c7509831969c25fcfa54268c132e0b44267c133e14e1e84cd9384c98bacb5097b216132e4eb35452fd099b209977a13,0x1c4b6df4a84d9bd08652fc8abd540b8226]) (by decide+kernel)
def stopd6_54:=stops 40 [0x42c86c20068cf4400874e74400784e70cf1e12bc0489956880045c91800859725200d2e32c01a5c75c200b8cb0069719e0060a39c600f0c38c623a956304d4ab,0x803c10b24a400042c86800816676a20010b20e03f043b007e0876802d129c01a08b33c00679a33c00435d907440021a41e10014731e1003c63c20013b20f0800,0x110008e1070029610ed008ee57800820e76801432bc004d8771e0cf0873802e90873803550873882800863]
set_option maxHeartbeats 0 in
theorem stopl6_54:stopL6 stopd6_54:=stopg6 (stoph 128 220 [0xfe1384c38254c1f03f7084e380fcc904e180fac5cb9be84df809b704dd80f7c129e003db7a2136e09b701ebb27a07a6436971385c0df5396973426cc05c1e5c9,0x25bc76285c118c12de09d72704571704530089e4288da88112c85384e983e1981fb6d0f85b0f84cb8101c12b609cf04db8267c13960403209572b4449c3d4e07,0x4ef809db0233805384b58118c46d4116c8]) (by decide+kernel)
def stopd6_55:=stops 40 [0x6011822cee0118eacee0075318ee007a31ce0096421da02454af0010504eb08f0010eb0830853800830873a20190220e0020439ca0020e3980041c73e43c10e7,0x6f007d690e70cf24d2bc0116f63ac8b433d21d60291ac9dc008b691dc02464af01b0c1dc0094caf01f8c1d820a02a18e2e2122538b8c8b95e2e211657803d18e,0x24d877104837275917a42b40136a43b4027f95e29290af007f657800c348738091d2be46c]
set_option maxHeartbeats 0 in
theorem stopl6_55:stopL6 stopd6_55:=stopg6 (stoph 124 282 [0x1046079f26016a94263c12c6484f9904f79202665409ab004af802c09ef04ed8272c8271c138609bb04d395b332a2427ac13ce413160081f532882784f1bd4e9,0x47c13ec027bb7f04f3024b83d012bca3f6c7c048b5aab9681fb6d0fe4f40f826068d5013c6424097704fd827cc9384fb8ba504b98277c139e33ea137e09af09e,0xd7a88247c6ddd]) (by decide+kernel)
def stopd6_56:=stops 40 [0x6189b9ce72a19e5792a9e23c012ca43b40241413ac23c0243ac020095e10690af009021ced007fe57804838ee2eb48578014b48768091f2bc74d215e00ff4af,0x33ac016995e03f05c99c03f0459dc0033ff1dc03f3199dc018c7f1dc03f05c99e10740af003a81dc88f5039c06ca0770a4d02be51ea073a20030673805c72bc0,0x23195c0320cb99c0095f419e4ae78af01242578047923c0620b932c25c06232c0622d]
set_option maxHeartbeats 0 in
theorem stopl6_56:stopL6 stopd6_56:=stopg6 (stoph 80 319 [0x705018dfc281c04ff80281c0a76f43e0299b7f2e0a5ef4280c827fc0a4607a367ae07c36d0147c24fec146c815cc0a2e0f8289b7f0143c9009c302878dfc4890,0x2b96a4e05c7d47b915abdca054]) (by decide+kernel)
def stopd6_57:=stops 40 [0xa95c00b0dd99e002bcb19a017d4af4400f1641c01b595e4044c01642c049195e8800ce99e4000ce99e02e0459ce8805c31c8000c331c00618459ce2260030ce7,0x1a10b0cf3772bc9bcf0679d619e362579e6392bc049294e011ecae008f657806372b8028395e292a0a578a4a8195e0100caf0075a57003ad2bc01e0b539c031,0x1b11f4ee0193619e018ecae3853c47804332b33b0f11795a4001179d200df48bcec0124e5790113]
set_option maxHeartbeats 0 in
theorem stopl6_57:stopL6 stopd6_57:=stopg6 (stoph 75 642 [0x122e7a5996fa68e65a598ad36087a1a22e4bd442d0f4472a8ed43e8ba3d5dfd1fafa09da3917a1ff43e27179c0bb47207cd2d02eb89]) (by decide+kernel)
def stopd6_58:=stops 40 [0x56e679000272678e99e2bc8643c67809292bc020295e00ca4ae006525780c9b0ce007b61dc00e8f61dc03623f9dc00e5f61dc0360f39dc009dcae004efb0ee,0x1e1c73003c38e7641c878cf007a4bcee44006c4e70837047800877066801ce0ce0039c19e018fcae0125a579c39e2bc031e95c024acaf005aa53801d3d06790,0x12a282559e1412ad90cf15e00f0a09d611e00f1d68b21e31c01e41339c01e0af394]
set_option maxHeartbeats 0 in
theorem stopl6_58:stopL6 stopd6_58:=stopg6 (stoph 98 643 [0x14e05a12cf43e459969c97aa3b54a694f5cf52262c12cb96da74db1dd3ebfafa494af164ad51aa82f2d0a7041105a08249cb81628ed4b402d3a61eae48fa1224,0x252a8dd413a7245c6525aa8e5534e9c]) (by decide+kernel)
def stopd6_59:=stops 40 [0xf3a40057b249d80090c2bcec0048615e76802d72ac012195c0090caf0190719c004ac71dc007483b8006095c0030471dc00705f9dc0320e33c032395e01914ae,0xc9e57004072bc009c85c99e00ebcae0075e57841a8795e106a1a57a208f0065802970873b40043c83b00043b269d800a5caf01902bccd0015ec9674802d70a,0x4fbb0be1eb1c5f224152dd10f5843d4049a94e11e024cceb08f00a2275847806513a823c03289d611e024c4ea]
set_option maxHeartbeats 0 in
theorem stopl6_59:stopL6 stopd6_59:=stopg6 (stoph 139 651 [0xd402d22e95cfe4488ed7229607c3d17a9d3da1e87b20d6d906b20d4bdb5cf6d241afb20d58b0481f2454e0a409157f41f70ea47c48bbf21542450fa4e21690d0,0x58979c4e7123905389d1aaa4e42e28aaa2705ea046aaad42237520537f0fa4e8e577f00f942916a5a725aa8e]) (by decide+kernel)
def stopd6_60:=stops 40 [0x91057e210cba75e265b2ed96441561662fe5e87db2b92ecaa1f64b95087d9661f658b50fbac5a841c1327b1ae842dc232997aa6e3f8de842c7ac9b8fe4fa38be,0xb67e14ec0b64a7188041d630a20af1cf10538598bf883b7f0bf883b64e441561f62195cc76550fb106395087d8838ca8441561f620b1ca1f75841ca61a20af30,0x1810bcceb1820d19f27637b0102ce63938b010638c6020e3205b255ca2d92ac]
set_option maxHeartbeats 0 in
theorem stopl6_60:stopL6 stopd6_60:=stopg6 (stoph 95 660 [0x9902a681b906da942aef9164134412854134419820058966c7bbca1504424b3120bdf52afc11c8b20bbc7880b0e22121981c10a7c95522c11ba87c0b4c935]) (by decide+kernel)
def stopd6_61:=stops 40 [0x441041641ff041076882d129d10410690710697196304163ac6080eb3ac632f95630bccab101d657b2f8de8860410918c0820b2523041a32c6083475c21820cb,0x41dc38405f9dc65220af3ad1057857882c66a2b820c7108f247e2481107584be21065e2105a675e265b1075882d32bc20808739420e1073041c20e70816620ed,0x609f97675e20af2d70af1074921857883b4b5c415648620af12b1c20ee1c2241dc18238]
set_option maxHeartbeats 0 in
theorem stopl6_61:stopL6 stopd6_61:=stopg6 (stoph 99 665 [0xbcfebe925477d26fe25ebe4a75f7d1ffdd7f2088484197908b42cb7589f6c93aa455493fa17dc865a7d8089aa3c0d8f342e686a44b4c7c85512cd102d2326d41,0xf50fe4ab53df41fe55a9e9ea44]) (by decide+kernel)
def stopd6_62:=stops 40 [0xc3b12ac43d715621e30ab9431bc43d814e21f48ae9411ec2dc7134c82dcb30b70c72e82de9174882dc21a727e3da213f39f35e4f44fcbb4427e10d54427e10d7,0x789ba3020789f23120cbb0b11868db501e25e8468e74670468e0d33382344ac71bc11a3a41bc18211a38de08d1c17e6f0408d1c6b4a58f72923dca38df28a378,0x253c7f94d1fc233097a30454bb1cf344bb20f12d5913f96a10d0]
set_option maxHeartbeats 0 in
theorem stopl6_62:stopL6 stopd6_62:=stopg6 (stoph 114 673 [0x1a45b160058968f7ebe1ae586a48b72ed93fcd060b32e4b4a74bf1125cfe6a6b0b69f04d13e097423913e09662053168449a941bb5d621a21bfc890c44100c43,0x75080b02c531e2287c52d38]) (by decide+kernel)
def stopd6_63:=stops 40 [0xd74018ef0ee208031cde20cca4f9066327d00a193e8e610b79551fd022397d2a63f9018527e10c293e30ab8bb1830a5dca88fe4105832c82009b3685cc38cbb,0xefc3d86d4774be3b3f8539d9fc2bcecd814e14a90a57a42fc2dcb3ec15659ff0b36059e59cab8bd93e4038d01b6410040ce42d9203a13d999d916ecce3f90648,0x3b426cae15509b2b86d426fe1ec36a1365f0768ee95c2aa3ba570da8e]
set_option maxHeartbeats 0 in
theorem stopl6_63:stopL6 stopd6_63:=stopg6 (stoph 42 554 [0x1b77ce9d0840d2dc481ae07c9684819275c49ee0887dba917]) (by decide+kernel)
def stopd6_64:=stops 40 [0x8f075900960eb382865d9ab0478529a23d81a25c295415e33e1365ecac8fe2f213657c609b2f99b47f501365f2409b1773b43b426c5dcee66b1772bd9a4824af,0x5832ee5829c296e14e18760a72018670d30eda8578bcb029cb6ec15cc0b6cb68d60ae6118b61033918ee8ccda5f4695b2fa3582bd8462dc554215e13e5839c25,0x419bec196403b4ab602cfd8d327161d8d361dac1c640b]
set_option maxHeartbeats 0 in
theorem stopl6_64:stopL6 stopd6_64:=stopg6 (stoph 114 686 [0x5b7720fb9ee27c02c04d100175c49e65a6e708b340446fa906db61c496fa467a699fd482b44505daba82588e827e7ff702c53fa7dd21494d3f5307d02d20cc55,0x195ee8534d6dc87a85d]) (by decide+kernel)
def stopd6_65:=stops 40 [0x29d84b096ac257c9795d60538c16726d807694e2aac0a7602cf60c70a5602ce63852b020939c555815ec06d4b7167b0478528b391ec059c970edf05590d160cb,0x94be9711fc2b44e4be96f1fc2b4434be96d0ad2bc5565acaf1554857cb48de1dbf0a7155f8538dafcb073876fc2bc6d6c15f2cec09718c059cd3612ca4bcb1b0,0xc0e150758c501d67d070a82bc628ec79a80eb2f860d2976a06]
set_option maxHeartbeats 0 in
theorem stopl6_65:stopL6 stopd6_65:=stopg6 (stoph 86 558 [0x2b7de84b38250defa7f544fd815b6049f3cb0adb240ad7023b856b8516dd1042082842dba3c7536d0da745c1dd7ba11df2c522e2285214913a10fb]) (by decide+kernel)
def stopd6_66:=stops 40 [0xa80873a80810e7aa80838f6973085ba8083127b28081667e2835d8d75033668de44a0d1aea066cbe84a069cde84a0b1baa069cbe505971f2a074571f4a0744be,0x21ce44a10b1da44a688f8444a47912ae2ac89461572ea3fa80db2f9404497619aa0bb1a9505f2998fea041cbd501fe5f09ea82f99c5415ea02ccbe502365f0b1,0x18582ecf9181d61767d07085d95e1d61765f2439a23c624395688894]
set_option maxHeartbeats 0 in
theorem stopl6_66:stopL6 stopd6_66:=stopg6 (stoph 47 595 [0x12fe7d2a54d7d0aef670bfa20d07da0aeb277faa939748412a52c51096f04b5844259d9e15ce7e6a902b8d6f3caeb]) (by decide+kernel)
def stopd6_67:=stops 40 [0x3221a36c61aec69ae13b2ac62e13b3ac60e89761d6689f0eb5c5d8b1840bb39c20e0bb3d8a3c216e102cc2ecfc8434e1766f422c1766e8d385d97c303842eceb,0x976c8616630384c1d6303acd1b6ce23021d62d610af08277e0eb20104eceb181041cf9182865d8c3b52ec604ec276918c08312798828c08699a13b23c384d11e,0xc0e134658c0e1346d8c6068d31891268db1970d1a63066cd1b630d04e9b68861a34c65c2cc60cd]
set_option maxHeartbeats 0 in
theorem stopl6_67:stopL6 stopd6_67:=stopg6 (stoph 103 431 [0xcffee16064fa7e7f0b037b8a7dd51eacb3f87014f9a15fef7e8ac54265dee1b1e7a0fa0857d951a815eecfb60575b3d084c5965a8ffc261c93bff1ff85799217,0x1e853182c1c9ff4b7ee5bf70ab747ee14ce099f0fb808465c1f4298c9f0aff05d5142bbc12ce04f]) (by decide+kernel)
def stopd6_68:=stops 40 [0x3020e3c86041c798c08cee798c97b0875cbc8c08758c092ee7d0413b6753ad9cc209d9d62d63021d63038580448c9c460434ef0c08593118102ccf918684eccb,0x303ad1d4eb181d65e6758c98326c64c09572fe30ab67b1bc56c61363055c9b0eb4752bc3acbccaf1823a10f91864e5d846792ee5f421762c63021c63020439e2,0x286689f1d1344fb3c8f6319dcbb67d18276658c67b2ad9f461362d630ab0e113b2ac6059976]
set_option maxHeartbeats 0 in
theorem stopl6_68:stopL6 stopd6_68:=stopg6 (stoph 109 706 [0x4054b8c7a7d3f3fe48f4cd154f2b3fcfd5565b854f6a904adcfe9ae78a8a0b64b3c553aadb8f4e6b1f94f827e7ff722d3e25a74eeac5d973fa7dd4227f14a7cd,0x9e3dd0f7367ca86d015f7dcd02e64554aaa7b65a02a697750d01504b8db3d9f2b6e435d07da02b]) (by decide+kernel)
def stopd6_69:=stops 40 [0x884bcd1af09912e4a610b70810eb8f1083971e41072e3cc2059ae3e6e1a5c698cd9a5c6d8a19a5c6da234b8d3b8b8b319b5c5d8e89a5c6ddc34b8d748b34b8db,0x6a841c68d60838d1ae10d0839bb0820c49af0820599bb0866c9f1a7344fc467f2bc4bc20439ea25e1071ecc82163d44bef042c92b2344b9939a27c4bd224d19e,0x9e9a27ced4d13e91a689f0831268d7681084bb4084346b88e84346e8b1843463843410e]
set_option maxHeartbeats 0 in
theorem stopl6_69:stopL6 stopd6_69:=stopg6 (stoph 95 395 [0xc304236c16460a7304e5944a83238f6229f0643204b8599b281146ae444fe164e116c2cbc0595944a93f8591ad81376512a90114859382c8c826dca255222029,0x40a6f5064b4ff905640b472615f73f86a3554fe20b27085a182cfc1676512a166e9f]) (by decide+kernel)
def stopd6_70:=stops 40 [0xde081667a90081666e840b33b73d450cb13e1cb5821eb7bf043d4287f043d7f044913d5a0c7f48f085bb40838f69872d12dd44cb44b732b344b87f9a27e6145f,0x87706a841ce0d60839c1ae11a2cbd9931fc234497b3223fa9a8ff31e3fcc68ff3162fcc48fe11454b708d0e4bb438be1ca10b1ea53e10b50828658dd685085a,0x51e1071ec1073a39c20e0d339c20e907a841c17e7a84]
set_option maxHeartbeats 0 in
theorem stopl6_70:stopL6 stopd6_70:=stopg6 (stoph 105 722 [0x554e70e3f5e5745bc50e9cf14ff5c4092b9fc1ba5326a9d552114985e281bef829dd44480b0f6e5844a48573817ee964f7121fb817ea67badb6cf750fd1028d,0xb6959f85a68ea9a66553dabb816b8a66d53eaace25a7af2ba2de2d]) (by decide+kernel)
def stopd6_71:=stops 40 [0xf08d1a5eccc8ff32e3f9a58f669610bb9951fc494214e10bd4b50839d1cc1073a3d8a8c20e3d820e0d339820e907a041d20f60c10838f608382fcf408394ecf6,0xa674be1038cd26670819b7c633840cf4639840e34cd9dc20718eacee6918c570819d4c63b99462de306397c20719a4ccf10336f8c678819e8c73b48c62bda3c7,0x521192fa67c7e493a85bb40e5a873de0c7a873b22db2d99462da334197d1]
set_option maxHeartbeats 0 in
theorem stopl6_71:stopL6 stopd6_71:=stopg6 (stoph 147 731 [0x644a4ca9a72b58658653f54a7a69da99660a8caf4a85d96279229929d2a42be2a4d758869a2ea1fa696aa695a8607e933d3258352d015ac0ccfa46a9a42b6ccf,0xe8fe2f43e00581f0f4487eb9efa07cb417a29816947bc794d58f4f8e86cb4ed63d29437eaa7d73aa155c566501a3ea2628d0a1629c2a4254e546a9785b97c5f9,0x2e3d222dfb]) (by decide+kernel)
def stopd6_72:=stops 40 [0xe95c2de905997c4b637d225b2be906395d36a3f994982f66cc7f9b11fe6bc7fc535a5dd29ab2f9a3e917d3522fcd38df34a3dcd18fe2da2325ecd08fe233b0be,0xcb4424a76465a53dc3b92da934b96c6b748ba695a44f52b85b529b92fa6de917cd290849ccd195239a912d95cd2912d9dcd292a49dd49a5cb735ba45db4ad227,0x10b0c72b8cb496caf9bb1bc]
set_option maxHeartbeats 0 in
theorem stopl6_72:stopL6 stopd6_72:=stopg6 (stoph 65 347 [0x7bee4408b501796f6016916a2d3d0bc7080bc3026f8178e0bc303f85a21f690b42d159fd37c2dc8dfe4]) (by decide+kernel)
def stopd6_73:=stops 40 [0x96ac85b4b565b0b79c51fd905a96f3863fa479627da6d91635d1322c6bb29c12dd9622cc2bc31cbd1c18e5f34c8fe1ca18e570b686397bb031cbe9bf1fe6f47f,0x7653aa5b4e9b22cd94e896eca73c979cd644bb29cb2cd94e496a92ec8b36410e5ab20af2d590e2d990e2dd91dd96c92ec8bb64d3a53b29c72dc83249535d9083,0xd423fb29d72d5934f96cc9a7cb]
set_option maxHeartbeats 0 in
theorem stopl6_73:stopL6 stopd6_73:=stopg6 (stoph 71 751 [0x344e2b69ed89c14982812e239127164f55b4f6c4e2350a0be4f4ba6261fd13af53d7cd4e3a937d2e81]) (by decide+kernel)
def stopd6_74:=stops 40 [0x8fe27bf8be9dd1fc74ed97d3b238be201c738eb1c513d2bd266215e932152578858e2f880858409d627a2165708585a97c50221657446a32bda84717c39a64be,0x4d95e5329365ecf88ff703fcb7b93de53cf6dc29d4e47f201561666dcf58ff8a7a4bb0e5c45de29e72ef14f29573c788abc41c65dcf08fe1cbf8befc1fe5f4ef,0x722626579de8b795e72277a5e85acf995e5322de57989a]
set_option maxHeartbeats 0 in
theorem stopl6_74:stopL6 stopd6_74:=stopg6 (stoph 50 722 [0x5e982f3c1a96d42f4dee88a85e781008911ea47a92bd49c304e25f5f1349a4e69a9c31d]) (by decide+kernel)
def stopd6_75:=stops 40 [0xed523bb5487f96e4038cdb4db9ff1dc9067f4979fb24125c6120966d4ef0af6a57857910cfc95e442a2e57aa085a8b799f3ee16a2de679e0b516f39e7d42d4af,0x98784a95e39c3a3384ac738378748706f0608e706f0e0bf706f0e70e8cfa071dcb54d12e30b54b3a05d85b9cb8f397a6d23beca032bcda7616e4ee8fa5ed008e,0xe2f72bc305d15e1a617e5786085f97ad5af0af6ab785788190f95c20643e57]
set_option maxHeartbeats 0 in
theorem stopl6_75:stopL6 stopd6_75:=stopg6 (stoph 77 757 [0xd77dfd51aa5116714abaa1d216888a058975c4e274654aad50d3a8954a228e9a8057b809702c51cca7455070e910459caca882b209701cea75738169]) (by decide+kernel)
def stopd6_76:=stops 40 [0xbf74770e0d30bf3b83042fcbe0c11c17e7e17c8e0bf37950c705f9f5412382fcfa12b1c17e7e05fc82fb20e74679e1ce8e72fb1c5789586995f21d15e25720bd,0xbe12b1d20fc0d91d20de6c3a41ec38bdcae0c11c5ee77060aa28e3b8304a0e3d8305d15c182e8be0c11ce8ee2a30c12f830470699dc1822565f0608e907e0e0,0x25741638ee2fb1c5717d8958e3b84ac73a3b84ac70699dd21d15d21d17c3a43a3b8a8e417c3834e41dc2572]
set_option maxHeartbeats 0 in
theorem stopl6_76:stopL6 stopd6_76:=stopg6 (stoph 131 761 [0x50572f3e9af2a9dfeb14aad73532d3bf8a5553bfa549aa50943e93e7d1169975f2b3aa548aa6b2a817ef595523b58d7dddac6a937994de65344f38a94253d6a9,0x562d396b7f2454afe9cfd69caa0abff161f5aab9f525545cfebeb5d6c3aa78bf2d2a4a95aaa1e7a569ad5b555855514d4f58540b37f425a7dfeb546a05902a4a,0x4eac7a9a9d0b225225dfc817297cb325151462]) (by decide+kernel)
def stopd6_77:=stops 21 [0xf2f686c77a191dc49685caf1255192be85421cada130872b42be844bda0f0af2b720e74671e1ce8e64191ce8ee3711ce8ee4191c5f1b88e2f8729e97d41a38be,0x50e8ee59a68973633a52f56c436cb729344]
set_option maxHeartbeats 0 in
theorem stopl6_77:stopL6 stopd6_77:=stopg6 (stoph 60 659 [0x3862f8502018b6339d15ce1efa18ae02ecc06238306c5961f4e062982ebc686218305d658270c4b05d7830fc6fe189e37f0c3b062593c9358eab2ca17464c915,0x408317cb]) (by decide+kernel)
def stop_d_6:=((((((stopd6_0++stopd6_1)++(stopd6_2++stopd6_3))++((stopd6_4++stopd6_5)++(stopd6_6++(stopd6_7++stopd6_8))))++(((stopd6_9++stopd6_10)++(stopd6_11++(stopd6_12++stopd6_13)))++((stopd6_14++stopd6_15)++(stopd6_16++(stopd6_17++stopd6_18)))))++((((stopd6_19++stopd6_20)++(stopd6_21++(stopd6_22++stopd6_23)))++((stopd6_24++stopd6_25)++(stopd6_26++(stopd6_27++stopd6_28))))++(((stopd6_29++stopd6_30)++(stopd6_31++(stopd6_32++stopd6_33)))++((stopd6_34++stopd6_35)++(stopd6_36++(stopd6_37++stopd6_38))))))++(((((stopd6_39++stopd6_40)++(stopd6_41++stopd6_42))++((stopd6_43++stopd6_44)++(stopd6_45++(stopd6_46++stopd6_47))))++(((stopd6_48++stopd6_49)++(stopd6_50++(stopd6_51++stopd6_52)))++((stopd6_53++stopd6_54)++(stopd6_55++(stopd6_56++stopd6_57)))))++((((stopd6_58++stopd6_59)++(stopd6_60++(stopd6_61++stopd6_62)))++((stopd6_63++stopd6_64)++(stopd6_65++(stopd6_66++stopd6_67))))++(((stopd6_68++stopd6_69)++(stopd6_70++(stopd6_71++stopd6_72)))++((stopd6_73++stopd6_74)++(stopd6_75++(stopd6_76++stopd6_77)))))))
theorem stop_l_6:stopL6 stop_d_6:=(LA (LA (LA (LA (LA (LA stopl6_0 stopl6_1) (LA stopl6_2 stopl6_3)) (LA (LA stopl6_4 stopl6_5) (LA stopl6_6 (LA stopl6_7 stopl6_8)))) (LA (LA (LA stopl6_9 stopl6_10) (LA stopl6_11 (LA stopl6_12 stopl6_13))) (LA (LA stopl6_14 stopl6_15) (LA stopl6_16 (LA stopl6_17 stopl6_18))))) (LA (LA (LA (LA stopl6_19 stopl6_20) (LA stopl6_21 (LA stopl6_22 stopl6_23))) (LA (LA stopl6_24 stopl6_25) (LA stopl6_26 (LA stopl6_27 stopl6_28)))) (LA (LA (LA stopl6_29 stopl6_30) (LA stopl6_31 (LA stopl6_32 stopl6_33))) (LA (LA stopl6_34 stopl6_35) (LA stopl6_36 (LA stopl6_37 stopl6_38)))))) (LA (LA (LA (LA (LA stopl6_39 stopl6_40) (LA stopl6_41 stopl6_42)) (LA (LA stopl6_43 stopl6_44) (LA stopl6_45 (LA stopl6_46 stopl6_47)))) (LA (LA (LA stopl6_48 stopl6_49) (LA stopl6_50 (LA stopl6_51 stopl6_52))) (LA (LA stopl6_53 stopl6_54) (LA stopl6_55 (LA stopl6_56 stopl6_57))))) (LA (LA (LA (LA stopl6_58 stopl6_59) (LA stopl6_60 (LA stopl6_61 stopl6_62))) (LA (LA stopl6_63 stopl6_64) (LA stopl6_65 (LA stopl6_66 stopl6_67)))) (LA (LA (LA stopl6_68 stopl6_69) (LA stopl6_70 (LA stopl6_71 stopl6_72))) (LA (LA stopl6_73 stopl6_74) (LA stopl6_75 (LA stopl6_76 stopl6_77)))))))
def stop_x_6:=toC256 stop_d_6
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_6:3101=stop_d_6.length:=by decide+kernel
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 105 105 3101 0x7fffffff 0x80000000 (ofL [0x80000001,0x200000004,0x800000010,0x2000000040,0x8000000100,0x20000000400,0x80000001000,0x200000004000,0x800000010000,0x2000000040000,0x8000000100000,0x20000000400000,0x80000001000000,0x200000004000000,0x800000010000000,0x40000000,0x100000002]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nl:=3101) (nx:=stop_x_6) hs stop_cfg stop_l_6 stop_n_6 rfl h
def stopd7_0:=stops 40 [0xbf201e65f86487997e1e7b8bf881e65f879962fc25c3ccbf0f3b45f9c0f32fc107997d44e1e65fd1287997f4461e65fd1087997f43e3fb57f62ec9182f46547f,0x15fc032cafe168afe070afe008aee013a57f00852bf8682fc84c7fe026257f0bc57f0dc57f08857f02c5ff00a92bf8022f83cc274bf0850f32fc3cdc17e1e7e0,0x700a12bf8162bc25f815fc0c]
set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 297 108 [0xd8d229ac13d7146904feff48956c31d0afc0bc61a0b7bfc5bfc142e85bdfeee916ff2da7634918ad487114ee923dfe08db1d77482182770cc7723a08086c5dc4,0x8f5cceada32a70519ff032f2569d2528fa684a7418bba6059713a25b101cb323e2b4d0346d3bb91f2d87c99edf10f96d146bfc4a73c5c91f13ba4732d0ccb6dc,0x4dbe253bb8825119b12989b62579415e52da4e2c9659b771ae5a0824b7d5b5c50d89a444ac289b790b890536e4522441486cf6b03898c]) (by decide+kernel)
def stopd7_1:=stops 40 [0x732c579b9982bf82a695fc154cafe1a0afe012257a2e057f00d52bf851495fc084cafe0e0afe1e0af21c0afe019257f054b2bf82a895fc029cafe1d8afe128af,0x6500b7a2d1fe8ac7f49d1fe540b47daab8ff02c15e14b00af81f0b76100b7947201f6aaa3fa20500fe200a01fd281403f81400c53f8140307e12e8fc08974be3,0x5178ff00424b7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 383 129 [0xea4a5d644eada92829296c093c9c11c919b9b024b174fd29d41417fa6df11396d146bfc0247274e5ae5b12702e1c112b7d3944e260486049ca6e46044e2f18a9,0x4ce4e8b6049e0098c16fa45d64486b89c38209812f8365b025b12f23002370f0a04ae4eefa723ba04ba041a270d85c569a004a648da777024706e5cb61f20db,0x1a16050e009ecc59628139b3fa2172a72cd0100e050617b027f5ba03813d8b3106cf4ce04ee039ec09cc2232d2cc026f2661ff4ab6a8a9c1467fc0094d9009ac,0x240a7c2029f1b431f06b86cd0029b0898efd040c141092e1b01125d6ffc86c8f49a25b0b814b800a5c6c4f2204f73814987a5028f02581418028b11604fef739,0x251da8103602262340d91e266881cdc791021b4688e65b9102]) (by decide+kernel)
def stopd7_2:=stops 40 [0xf193805e871c02f95647f2015700fb8901e1df4723fd1b8ff008ccaf1ab80579ba8ff0055c9f105804f8dfc02f68d47f4500b1bf72016e18700b7a331fe8c47f,0x1528fe3f300bfa431fc21603c3bc7d6017f007ccbfa411fc706017b47e3fa280e0df14b805ed1e8fe4206837e06c2f956c7fa3b1fc8400813ec56e013e323009,0x8010e5ec01c5f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 423 120 [0x76054610ec71fe411011f8d1cac88dd32282023b1a3904f713448d011badcffb66c009bc201179dc110c0a2104720115928dfe06e7fa8c11304131286c4f2204,0x9141099a08da133400acc84cd002af0a0c04d4206d3f90b85c8fe44265d02083431f040506229dba1a261e99d06802ab0a37f8a8f9be74a050e7a51df6015393,0xe0a586e9f4a3e080815b8093c27c0aec8024b1762d3b3fc14fdb940adc27ec8a2260afb63b1cffae2ff33dbe262bcb75fc7f22a2a2e80acc055e46c1099a06e9,0x7c3d805ae4c02d321d123f02cf6ff77c2e059610ee434740c4c8f85b900b1c27f4afc43a57e3b93d1d031d9a3a1ed71021a21ba84c23e36c4078fa02c3015f84,0x46c1004b64e8dfe0058617159150af0095c9d6ff16bdd23f00b9c05c602df0816d9df0fc0afcc8ac0a051e7]) (by decide+kernel)
def stopd7_3:=stops 40 [0x4be042091dc001123bbd02247f0fbc02fc476017b4923fc03bf2fe010597d48e3fc00892ec336017748a3f8fec02fd5747f1fb805fc02352bc58e015f006ecbf,0x97a22608bf045065f905808fb58d8bf580821fa083f4bd0448a5e805808ee00b011fcb01063f9102247f100448fe940891fc0890629fc089183f0b74117c0865,0x83723f811e097e15a3f8232f2f4108f]
set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 309 186 [0xef24971f1043d2a722941090f8a5c8c5107ff224f1f4185f23b85af698eff13aab96fe477d5d0a222d7ba1a261ec7c6e14ceba1509146ff151f37f21432df1d0,0xe749ccaa34a8fdce0a397abf3fa118e64607ce1a2230b43639887f4670ccb48f934154657e21d0865014b3f42827fc15f6c37e3f5cafc743d89da234101a293b,0x250732f3c55bb4741c82213e81cba5103821b0426d8939d219831fb69b2fc23c894202d0e865b166c42f3b960d72d81c17ff62b73f5e4769ac3d04e7ac39e]) (by decide+kernel)
def stopd7_4:=stops 40 [0xee03d023b807a047f029813a7f100530fe053371fc0863661fc0a6183f0104987e66045766045f020c5f0255f2f8802e47db6e45ff212d2ec104e47e8005c8ee,0x12a5f8b2822fc28c117e0a317e09f17a09f063f4104997a0824c31fa09ac4bf045fa5f8738fea07f04a0bff4d8b7f409b1ee0897cbd0454e5efa0410f5f40821,0x12627c1260c6faa044faa0418df04]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 399 199 [0x48e01af837681adb201ab840d4de9a1e781a78b76918700d2c5a0068e4019f90db3df2019980cac840d0c067e033b2c2576066e0333236bf8065e15b9f032724,0xc8381bd80d6c01c180d4c01ab83101b38d01ae67880c13bf03631a069e034b0806fe46c33f6889b037b006eef50710d8206e633e07c806de036b006cec806c6f,0xfc0e5c681a78ea5125fdf81c983f5288bf9ecf40efc077603b723757801d980ebc075603a701d180e7c4bc0e6c7b9f039701c9843dce1a181af80e3c01c580e1,0xd891c103cb6703880f1d681b03c35b8c48f403b764103360bb881a4edd2303b31a071101d7a3d65ce9022ad81d583862039f1a039033bf039b1a071ae20333ce,0x806b5df439040f3c07865781ffbdb66cbf08f201fdb3fd340fdd9d01f993a07decfce07d6003e701f1a3efddc03df01edbbf0e5b08c03d75bdf81e980f3c222,0x3d82089f52fdb0109d681d0a04235a9065b03d30bbe5f8eeaf8083e0106c8105c3b2f82098103d6c102c17e0203ad03bbe22f4]) (by decide+kernel)
def stopd7_5:=stops 40 [0x8be051831fc09f063f01049863f01060c53ddb062dc1360c7b8612d2fc514317e083543dc1040c7a820818f7048031fc1620831fc084063b81080c7f000418ee,0xb820c7f020c60fc041aa1ec082063d01040c7e020818f6041ad1fc701063f81260c6f024c18fe540831bca81063f8104a97c2ca08be0422e18fe0a30418fe051,0x830629ec09b063d81061ed3f810612d3f85141063f810c7863f81062c7f04]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 413 242 [0x4572045302278112c088e0443021f810ec086e34108c0806407ce00f5c258fe07fe043301cd03ff2f73c0f8217810ac5b0109c6c04072fe203ef09e07c6126d,0xb1b112d8e81ed804475bdf820981033bf0467022d8110c085635415a140e470103c4e54b7c82471efc10fd6882058011ac08ce030e08c633c0c117c1c116cb5f,0x7047f023db3c8c11bc08ee3bf2d9187047311cb76823783822b810bddf820f810046b0870106c4b55dc42108a04535a0820b8044f27dd03df0870141bb8db044,0x6b4011ec1ed04bf67825d8304b70259812bc095604a716ed23f6d04a3466824fad049b024b817ebe7aaf47bebf3c502498123de824583877f18090e04835aa38,0xc430503027fad04f302738b609f604f70704f3233c38277ad04eb6782738138c1c137c09b62d8ad03047f0259838609ae04b302698133c099604c702618b6096,0x2a58151c0a86053f029d814dc0a66052f02958149c0a46051f028d8145c0a26050f02858136c09ae04c3025b8d049f024b80f048719f9238d710199e0a0e348,0xfee0b26058f029b8140c967861c162d9e0609fe0587070d1a679f291c43efc160c0afe3e50e02bd815dc0ae6056f02b58159c0ac60157c0ab6055702a983054f,0x7df826f8131c08ee047307ca1f3c05a702d1b3cb67ca1c150c816143e7829fbdc167c0b36b4165c00a766a5cf0]) (by decide+kernel)
def stopd7_6:=stops 40 [0x80021077020c13a7f042820c7f020ce0fe041bc1fc401063f83241063f8106dc7f440418fe041861cfe04187c4fe1ef0418fe041b218fe0418584fe0431a18fe,0x9de0013c3bc48c0023bc05e04778208b2fc002dc7785580047782a45f800441a77800431a7782a05e800540fd0490bd000921fa0014e3bc0020d73bc2c40023f,0x1543bc0020876800410ef000901dc1620011dc00104e9de2be0011de78117e001098]
set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 335 362 [0x738664a561d358654b1ca1d21952962fbe7958690e50a195296281d258b0ca1d26596286150a1f3cb940d20ea94c173c3a1759728660b04aaf0e8df73cc940e9,0xe35c32e3ce09ee704c465e74db8242d07226674df9b84bcb86891627d03b7e5ed42313465b7e37e7b9c0dcfea43317a674fb2a445915e21486fb36adcfdb8982,0xe7c149ef4a4cc5fc77826b42ef49119d20893df72f055e250d976e742afc8ecd467b41162ed8b27a9c892bf51a222502ce48d50a46bf0ce35f88ce5a544247b6,0xb73fdfa49dadb3d27ea243703e4bcefdcbc2cd232a58d4caa9ab53d23886d26e9efed2c2a5bf4a9a89ac4add5ac62c56]) (by decide+kernel)
def stopd7_7:=stops 40 [0x2cef1130008ef000829cef012811de02915e001523bc007395e0010629de01b15e001363bc009695e00514af000a81da00109b9de001243b40024877800460ed,0x549dc0014e3b9a00047700041ae77000460fc000821f800105c9de78a0011de0010489de880023bc0021473bc0020953bcf0c0023bc01e0477900008ef00082,0x2a47f00042c277000441a770ac800477000431a77000418a7f000540fc000921f8001]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 450 380 [0x9d43de3bc4c762780ce6b69cce0337819ac28dfb2d24ea37e5bc91c97a35bfce6f90bcbcd064303178cb2d252a57d4baa9e83339bf25e6af5bfce9c86c0dc91c,0xaf1766e20192c22d11d837e05fa0cbd67f5bfc88779b5ef1771078973fdf833d882adb2d212a033b83746c425c064701215b76cbd5e369255f491aa1ae271025,0x48eae7236a8440d460d8834f81a6c00c9e5fcada97154fcaea97355ff5fa776e58d4047620d2eb736dac9683498068f0345801a1c20d06067f67d41abb15f360,0x69806cf0365841b1caf87c0677083618197c0d7ecfbbe95b9fc8af3519ed15e98337be950835d81adc083598061700357903558182c6abc53c06a708335848bb,0xc3d0d0f76db8387b39e61b9c1c2c0e0e0703037f81bec0dee06f300ddeb72306eb00dcece68371bd1de0ca65fcff836f92f60c46040db6106d77b34b61fc9683,0xa3bf66d5b9fb7071f0373b383a18101cfd933fb1eb968667b9c1cec0e6e07335a0e5e072b00e4e8c1c8c0e3ef4d11e65a5996db881c6d9cd91838b81c4d6890e,0x193d762cf1c7f69941d6c2b22bc4039181bac6c0b56e7d0b0ccb6dc1d5c0ea6360e9e074b5a080e8e005fb7a1]) (by decide+kernel)
def stopd7_8:=stops 40 [0xbe0011dc0021411dc880023f8f022f80021313b8002787709180047700bc08ee200011fc0010459fc0016e3b80020813b82ac0023b80440477009408fe0548be,0x6e77000490ec000921dc001183b00023077000550ee0019608ee000821d8001043b8002b4770005d0ee007011dc0010749dc00105c9fc00107a9dc00104e9dc2,0x1450477000431e77000458ee00084ccee0970008ee000ab1dc001503b0002a07700042]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 636 380 [0x606f37b0dd5b9fb7103bf877904077b1b01ddcbfda0ee63cc076f081b7f4da45076b7b07672b73e00e4e06ef003b18403af967f57b01d1c2bc1b723a487c99e3,0x732db707a703d1b396d1b5fcb7040f3e01e6c097a2fe1b23da0f2e00793020f1e078b03c3bd37d96e1680dee33880db83bf81dbc03c1967f7d40e5e23e7760e5,0x1b56e7edc7301f2defd3503e3951283d98b73e0f8607bf5b8039981c1c81eec081ebc03db967f41c0c0f6607af11c1dac0ebe075b5a0e8607ab037f8388037d8,0x4058201c1b0200c2b73e199683ff801fec81fdc0fe601fbd9f01fad6883f38760fc607df570407db1b01f5cbfda0fa63d40e7623e70b440f9e043b0737038584,0x4218c10be0833042d8215c10a6084f084258211c1086083f06e0841d820dc1066082f5a100e07df16c082b1b0209cbf810464103e081b040b8204dea4101e760,0x33c208cb20231c0461822fc117608b7045990457808ab208a701146089f044d8225c0dd641126088f01116cf8110e0883043f821ec10ee08730437821ac10cef,0x903011fecf811f6426c23dc684798237c1066b7923e408330660da19f0dc1b4efd1b5fc23bd64a208eb04738238c11bef4b30217c105eb408db208d7011a602,0x94b04a38250c0bf6091f049fad0863049d824dde8499824bc125637104938248c123e080b03f186fd1b5fed1048d8245c1226f4243c900a1090b0120e108822,0xc37104d38351b5fed04268c3b12d3e84cf8266c132e099304c78262c130e098304bf825ec12ee097304b7825ac12ce096303918199c12be095b04ab8254c129e,0x41b8b32d0279c8278c13be09db209d7004e98273c139648271c04e18104df83604d3809bb04db826cc59805848f826bd68479b247026ad5c09a7048f8732d111,0xb5050b8253c10fe2f6a014267605078d814165fc0a070adcf84a5821ec01406027fc6c249c1076027ec013eeb409f367e333d104f792027ad9f2d4bfa1209230,0x145e0a2b00ff64144e0a230143ecf81436]) (by decide+kernel)
def stopd7_9:=stops 40 [0xe000bb1dc025023b80050823b80021873b80021f13b87bc0023b80020d93b80522b8002a47700041ce77000418a77001af04770004d8ee00087b4ee00084b4ee,0x220008ee001aa08ee000851cee0008254ee3c30008ee007811dc001383b8002f077100008ee0019208ee000822cee00086e4ee1130008ee0019e08ee000829ce,0x45700045f0de822f812cf97c00118b9dc00105c9dc78a0011dc032023b8002d077000412277]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 749 652 [0xf96b9443df9b5feb171aa0dd25a5c2faa3acf9b3d4a103c2b57538173e241ad1b5fc37499fa052d91eb96d4ec725da5362456e7dc6a89705d8517f0d89267cb4,0x4520af4278aafb329995b47637e47486be9ba55f4a0caa822bede2cb15d8bf9b467edf2d225855a5101ada2f62b7e91daa035f72772958dad3544a49babc1515,0x3542936257fae5a10351c9a599293ca4154d8904da273e8d57220669480aa662fe24284e7cb4408d5669480a8912305942a028915b9f12ab905f654089040892,0xd3caa3744bc769afd36b051b5fd37aab73e164a46540dcb68dafe67c4ab50ecb25232a26e6d7f13ee7eb05fc36244d65a26eec4bf2d22a497a4f73e54d4b3ace,0x482448a76291257ff46b9739486a935514fc0d8915b9f0ce526ab93d37775cba0a43549baaff17f36267ed123a28bd04887790449b12bfd76a4e4ad60bf86eda,0xbf45fc376a40f8a835d7e9b5a36bf9e2a62824ffabe2891c4528ea4c54bcada3586e3bde528aa2456e7c5fd22651def2945517f122b73e092273e5a9041cb205,0x92b56a4f6b1219f2e5486e68a906b514aaf1b05492f49ee82affd0a4254b5ae7cd9abbe083748ad141988b5a86b6667ebb52acaddd7894b624d895fed04d684a,0xe247549ca9815336a7fc36adcfe4ad2fe2f417fb52087541aebf4d045fd6965ca90a5b9f5a548abb2524ea6255244a8a2bc24ea213ee7c49ad1bb85302a5b33f,0x909b5fc636a2b73e8da0476c8d4cf96e463eac8543dab90d6afa470ccb722c839fd37d4d61c442d4d72bb4558568545af28dd2ab]) (by decide+kernel)
def stopd7_10:=stops 40 [0xf1076820ef10768210f0ef1230420ef1041a578ac882bc10db97e2163f8217f2f4107797a88104c9fc40104c9fd28104c9fc08314264fe0460264fc0410264fc,0x841de0840539df281083bc407395e0840629ded8415e09b083bc409695e28a20af0420c1da084543bc1041076820820ef0436e20ef3010420ef10b10578217,0x45be5e821152f42c5b17e083c4bd044fe5e85882087e821012277a20420ef2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 361 778 [0x4c6899ed1b44156c38833f0115ba61d7bae6734040313c8432d53459c312c7a90c472cf862187d5fd675ee7c30fc67f4cfa44823d2a688061dadd1df9a95f6b1,0xff51fd7b00550a0fa8a36d106338318d01554035cfe41b7109a3f893f793381a0862f90ab8996a9a8df720c1f51062d8315d01557a19836e83415f33f362bc31,0xbf551fd5afdd517b0ea096cb7057ccfc57818feb66dfca818f6ce082e35c3dea848d4fed7db6a15ae70c77018e63735f25e77eff541fcd7a9a6c31bc831addfb,0x6578d7c4320c19560c73065384328d9f3e0864f81419365fedc820864b8324c191e10c8b67cfa59f88846a7e6b9fb6a15ae70c8701906146c44b1ea2468abed,0x382837365b13035cefb54acaa2065b83a1032dc3055cefbd40cb30d72d42e96c0e8ae2a1a612afc555bb75f1]) (by decide+kernel)
def stopd7_11:=stops 40 [0xc08fe0ac15e14a08af05f0b76008b76008bf947011f671b17e701043f4104d97c086849f175044f8249f2fd5fc7f200901bed9017e082203f4114297e2e608bf,0xfa12e0821fa0820549fa082183d432c1043d411a27e10227c4bc117e09717630117630117f807f0580bf940ad1f6dad17f684b4bb0412d1fa08cc4bf0434a5f2,0x209697e28a10bf0410b1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 451 398 [0x7a8385b9af039b9180fb6f40e8bfb735e0e48c07d77a0710da8108c1f4c80e2081dbe44088330c8193c0323ba955bcfc8927a9473c38c432fc86d0c1c8197649,0xf5528144ece1b007ef6759e066f84336dec427be4b603f5b381c365f918847bab7691866b81f9cee19a6cfb6b23a68667b3c4199607df562866384d8663807fb,0x3b11d477f180409a915670cef028c0ceb46101e1d1b67bd704339c100ea654219c6055bb41419c62dc8182082203ffbd0386c5eeb90d2d007fb19c11066980cc,0x6d8753e7abdd416bdd0d0f019ce0506358207de832b8386858341c1188681adc723aa30ce7040d833fc067d83fb73630ccb0102ef4a2500fdf8e86067b930cf3,0x82f7a1a3e039ec12d89f25fc9181056f40e8bf3d57c2d8ecbe8b625f86378209de832d8384623904630d1b2f497c4feb6e6bc4a3b60411bd0381a2e0d131b86,0x4f822d8e82f0fd57db1034bc9d0c2fcdc20ed3ca678188695939a86086938420dd40b9ed5ea041066409bb704348c1bb70cc8c]) (by decide+kernel)
def stopd7_12:=stops 40 [0x282087e8218f087e820868dd0410d1fb08104376102087e82305e8208b8f9041171fa301043e4602087e82c05e84c05e820980fd0410244f7440821ee1039cb7,0x10fd041371fb101043f4104ec7a85082087a820830e7e82083e27e8f782087e820d9087e82082c27e8218d087e82081ce7a8d782087a82083da7e820825a7e8a,0x4282087e82081227aa20410f504104c4f5bc0821ea082383f4104f07e900410fd0c904]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 435 527 [0x8357c1ab6efc8c355d5c41aa60d4f24cda8186a58d0fcefe310fc351c1a8641a7e0d3b24cdaa0d371aa30cfb5a2674831b9a9b0fc34cc971aa8380af7c0511c4,0x6bb9266d5086c98363c1b160d7b1ee1b0e0d7706a9834ec934cda86c188c4d0d7f20d7b06bb8353c9336a1ae610d6f06b5add1a0db0d6706b19364a66d4d0a8,0xc4370ce0d436fc061b760db706d78350c1b66086f1a66d40e2e0d430daf06d58421ac67543124d01c81b4e1c6a821b460d9f069f92699b5038835dc21b360d97,0x38378c686efb3c4376c1ac6087f19350cc706eb8374d6f3c21ec6554373c1b0da306cb8351c10ee34cba81c0dc7061b5e10dcb01b8e41b5e0d9f04398ccaacf0,0x12b9ee94c5aa0dfb7a67de298d5b71a04111e4086fb8ddba2388691848361b6e0df306f7906c380fc222d9c347c38b50221c63d40deb06718359c1106322a06f,0xfc22ac238d54e0d6dc386c1c2e00e13383540790229c6820621146306b6f3c383c1a56706a113e30aa21a0c382c1a4e089b18750e07066ede78701837fc112e3,0x968a071b8f4438cc184618bbadbcf022fc5e557be7a706a1c5e0e2b061c4e108bb17b5b79e1845b8beadb297f533c4388d9d5c2981510e1f061b9e0dbf06bd80,0xc35bc11a6340e6796f91087258b70e330723840607038d86e39c1a86d38363c1ad60fc390c1c7ecfb618e60c3b0467ab9480ab9f5c964b93d8838ec696fec33,0x33acf0e57072983ac510e4f1755]) (by decide+kernel)
def stopd7_13:=stops 40 [0xd4136307a824a1307e02119307e36305b821192f81540913dc39ea16e5ca08af17904578bc822fc9a4117e5523f822a92fc1042f432db16e089ccbe0410274fd,0x5de2045de2045fac38fe082a5e1de15241a57823332fc114097caee3f821092dd9022dd9022fda027877820c72f856435caf0478e5faba8fe401183f41180c53,0x335045f84bb62fc108d97c08f24bf04346]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 368 918 [0x2faf1499dabed3f50e1b1e70ccf564755fae4141899e9dba2582a6c735231c8b0d63aac75c406679dfac5536c6a81c433121c0c28943e751c0375ab1d573d629,0x56ed590383b954811b6e469572a915eae7ae212acf36257eb9c1124d0111a150a2026edd086b950b6cb725a35c48cb0feccfb70449490e678f3f382fd7c15e08,0x12d8ea4ccf55a222fd055bb6b888f6d73d8dfa2dabedc723b95f5bf0f19b1023bb5f567fb485bdb1ddafa0705788efd5bb4480b8cf53ec0d041c126d073abe82,0x23055bb4d22a188402c7224da2ab410da813d9af048c4aabe81cf606071d4e48c4aabe81d0843a94692baa5954073de4]) (by decide+kernel)
def stopd7_14:=stops 40 [0x2e70457823f92dc98c116e4c608bf1456c5f86c8c797ed863cbf14518f2ec110b93e42a089f054965fa20458df6c58bf0570b70570bf0c3045b820b32f96247f,0xb07396e35ed8b704b565fad4822fce04117ed87b4bfa51045fd278fed84b4bf1ed12d2ec152697ed66379318ee4c63f87e8fe1363f8221927c794113e09accaf,0x1b2d8bf6c2c25f8c6b62fd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 362 635 [0xe8d544adc821d3e41d368c280c1d2e77c3a6c182ade7d71081b9b0e97065b4e70381d2e10c61ab7699f6e0bc0fda124e733c0434ac5b93d96d5e9dba4627d03a,0xf7056c286d9c0e1ee90ab7681d7e0ebb3b875bb3c50759804bf0a1320eaf075383a8c16f3c7507558107538375c141eb7466a8bf35e07519d8e85f86e98282d6,0xee3a1c42420fb06b86c4f220459043afc8379c145ece8b550081875d840de30515b3a2f50de4f7c869687f299c11075b80ddf23150289d9c360143eceb3fd884,0xdb876983b3c076585e88cf41d8e230d1b2f43b0d9d19ee875788c28fc19fe17b82adda07ee0bb883a24201d562d1c96a1d340c7b2608725a23a18fe386a68e44,0x773ade7877183b7d90bf030a4322b559c3b2cad03b6c841d8e0cf0e1dae376e8420]) (by decide+kernel)
def stopd7_15:=stops 40 [0xd8b76ce0bf6de0bf20d8bf0c96c5fb6dc5fc46c5fb6ec5b850b62ddb52b97f4aad8bf6d4a65f9c0b62fc1362fc1360913dd1026c7bb61872fdb0f897e3ded8bf,0x190e72f8ac4113e3d2089f0418a1227b86290697e2b218a5f87386296f4b208af6b50457b5a822fd62c117ed87f6c13a5f842b62fdb04896e89b16ed84c4b7bc,0x1e90e727c24c7f0930e72f44647f1]
set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 310 932 [0xfce80bad22b6e1dfe00efb6915b7591d12de915d22a061dee0e1de61b69d770eef20c8dbb41b7699d69150ee70b3c3bac89540d13ac7751b79fa456b8907dca9,0x796e20310878d8b70f0b06c10f1712f0e9b69150f130787b3c484ac0f50f7911beedd644c3a043c2c2ade7e440813f9eb48a878390869d0f0307b79e3b6f3c2b,0x5ee455c0ed32cff616e4164979e47f9f42ae7e70d7c33105c551740d6aaada1e9b9c333d591d442ba4541418ee874487380795843c9d9ede7879183c7c270f26,0x241fb0ed70e44470b4111a390d89a020393381884ddb42ab9c0e7b1c82f03b5c909cb6d0bae703886546b9e96f3818879783b6d9c]) (by decide+kernel)
def stopd7_16:=stops 40 [0xbf8841a57d2e8fe2c241a578ea8ee3aa3f8acde2be80fe18e3f8237b27c954113e08de4b71d5045b8ea822fc56413c3bc564634af054b65f900e72fcac439c9f,0xae4f8828227c105397f4ce3fd328fe090bcb70485e5f9a4822dc61c7c49fa63045fa2041b26f8f786c93e0a984bf044365d86e822ec374117e08585e1de0a97c,0x44d65e822652f4105a97c082d4bf042]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 416 972 [0x2369e44082c82f01347eaa16a00bf60790d1fba85a1b1023f95f567fb42f25b1fdafa0710b4855bb44a93eab4b9e9f5247707eeb9c12b76a03883a520d1a2848,0xac85f8e8a32a8d2ea9be9d2d4d5055bb6b99cb9ec42dd09081d2a22f3fb4e8730be4b446e6c2eea99a224ebdbaee081704e87109081fb116e6866213b50206a1,0xc034855bb4cfb705e07ed092595ce67d71212d02adda67419b291614ca94babaf8943a206dda06088d169152fadbccd5049b8208819a28ea6895225b5f732550,0x8cf75ced525aa7d4e7857196358d6bccd631ae708cb735e06f6c4a2b681d17f6e6bc2c5417e502db129ada072dc83917bdbe4409ec77dc0e1b1210cb695d7381,0x684aeb9ccf0722f70528b4aa575f638a870]) (by decide+kernel)
def stopd7_17:=stops 40 [0xe0928cbfa6f1fe9b47f13d045f026b92fdadc117e09634bf0460e5fd358ff4d23f823832f4113697a08624be0446657822332fc6ac115e77a3f9338fe0899cbf,0xe0841cbd042da5e82d85f823cb2fccac117f4ea3fd398fe083fcbe041fe5f82781027790041027d8ad8227c644113e66e08bfa711fcdf47f2015608fb8809e1d,0x79c7f0df1fc106f97]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_17:stopL7 stopd7_17:=stopg7 (stoph 396 687 [0x20ad36733cd7c40385d9e5b5c41821d15682372056790ca87b9bdc891e9ec2dc0f6f01ed6cf23fcf2a547d8206e3bec4dda1d0ceb066b840c9721d58f3d098c,0xb88d4a85c3dec26c2d6d4070f7910219c1034f9101efe103ded9c8e07ae070f8f720a0f7707a215bec8285d4103b7c8810103f79102074dd4b6056bbd039afa1,0x8f2543d73387c586b91bc95ce7a1f0e03e0d9e29c342a83e1dec590721a1a350b42fc590721a1a550b448156ed01031641c86e4b40f837b49ac8390d0d3a85a5,0xaaf55632fdf4ac1b5042946165e7d2a6cbf103c0c0595b3a81506b96ba5b0f8f4619360b277a84543884d67f846256e4148156ed6ccaff3fbc8810f76e1c4623,0xe2f059b84faa3ec10b70f9306e5f88982beda743d1c073f838ac6c4330c064f8310c166633ea83d53fab9d577]) (by decide+kernel)
def stopd7_18:=stops 40 [0x828fe08c14bf044565e8219f2f4108697c08434bf04f0bf56f1fdaf47f0e5045f072822fd102706f9e6822fd294117f4f23fd3b8fe09aecbf339045f9005a0df,0xf0410e5e820af2f410e2f810e2fc7e4117f4fa3fd3d8fe08dfcbd0455e5e822752f8113a97e083d5e1de10a09e1de3ea08bf048465f822272fc10f997e61e3f9,0x903f8938fe0849cb]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_18:stopL7 stopd7_18:=stopg7 (stoph 447 997 [0x888fd8b22bc4f25b039ec8eaf8ae7c3db82439968a6719789a1d233df151b704a556ca944ea3b940636ed0b722107b885ef22487b82f5644c415bb5096917a89,0xd3626ed0e9ba34abecc958f3d102d6333fda0481aa168393387b9a8d3ac0f5f665a8708c10f714fb6dd73f21b1db75996a097a68247a5b8b3ccd50e201822ddb,0x66780aa07340410880ea686be174a672399f6abcd97d723cf69a2f73d206274d7d5cf115fc05548af345cfb7015546931056e63afb01d723b9f02541f6087b1,0x1ebec8150e1192597e8338513abd6153628eebf0144a4abbe5f9fd54fa9cf08feb8dd0c525ba50c3ac7b58fddf8e6b9c230148a8d03ae41b71235dc103f79102,0x2d519e81f60e42ffd89823aee594bf118f5382a835605ac835131e7e6b5d36bd2547a4a8835735ac605f81fb4b0a841eb9ccf07217faf9eabf3c775e0a518d54,0x2c2548]) (by decide+kernel)
def stopd7_19:=stops 40 [0x892ec334117750a3fd418fe35208be1fd045fd408ff4fe3f822b52f4111897a084e4be6bf045f8fd822fc12ca97e088a4bf0446a57822352fc58c115e086ecbf,0x2d17e70a17e57338b7685725b95cf42dcae4e16f50e3fa54842fd2a6d17667608bf1f7045fa53822fca547f2931fc106d97c0836cbf57d1fd5c47f0479e5f820,0x32ca16e50216e5]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_19:stopL7 stopd7_19:=stopg7 (stoph 352 750 [0x3a04de4417aece6781f2e33cb4164f4740bd305e78546853aa97e087455a08dc817964eea1faef72247a05f81fb03c6c5b872580fd301f9ecf23fcf4cd5391d,0xe07d7841031107918395c7f573af5506df220f1f07298ffae75eea83313821315e5b4f9c239681f56b7ae072790e820bdf7b439e3a0901fbc88100cb605edbd,0x96edc10e630b2d577ac1758f3d1d542f79101fbe10e5f2f150ddb8079384396c47166a87ae670fdb3aef1ae46b35739f95c83af8209dbbaf8b3d6d0bff6adda8,0xffddc0fff20ffb07fb83886e1fe6362e81fdb3dddc3fbc07e5b41fd61043a1fce0cc46e44479e607f184478e63a2ee224fe44ea42406adda8457e8fba88b4f60,0x6607b7043df2daa88058410071b0400c]) (by decide+kernel)
def stopd7_20:=stops 40 [0xfca782fc8142fc324a17e53717f10a17e5029cb729d8b79450b70a1285b9414f27ca0a797e13e509f09f285f943152fc8dca17e50b17e12e50bf2860b72950b7,0x8b76850b7281ae5b94b45b94e85b9c285b940e92dca07396e12650b72813a5f842942fca682dca04896e88a16e1aa50b7282625b94785b891942def142dca382,0x502a4b7293]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_20:stopL7 stopd7_20:=stopg7 (stoph 455 1027 [0xeb0342ddd0ba90e917748825ff81a4487e2246d82f3eaee903f14fba09b4860b1636c3f0cc0fc14ffc31089101376e84290179f9574b1efcdbffaed1244f7e1c,0x85c776cdbff773e2a821c118ba2c51b7ff6e7c5507fe7b12ee27387e2972580873e5425f82a93625ffdb82238d656ee5169f0e020580c1626db9602ef8254b77,0x829c8851665b8ad344c9769a6dffbb892087041ff86d20da6fbb7c89a43a44091488db0feb88440fd093e1d21f892ffd2ad876c3f11df6207f6c2bf4ab61ffbc,0xdc0f906b376e0af28e607b7040d01f8921d229b2f396c3fac4139128ea329ec491df40636ddf771248e1c1123ba4ce90de8b46c32e5492f481d095ffa43f77fd,0xf32dc8b220ccb70e686edc5791e8721a08f76e090edf8567b0539981c10ac11b4ebd24796c48dbc1281c49b12ffe]) (by decide+kernel)
def stopd7_21:=stops 40 [0x2829e4b9414f2dca54a96e13e509709f285b94a932dca54896e50d84b7a8f285b94a8d2dca18a96e52a2cb7237285b94a892dca162dca09996e12e50b72958b7,0xaf6c11ff509895faaf15fab715faa215fa82a4afd41ae57940f52dca04e96e2be50b7085285b94705b94f05b90285b864942dca6e2dca04096e15650b78850b7,0x6a0e92bf504e95fa8214]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_21:stopL7 stopd7_21:=stopg7 (stoph 483 1092 [0x3bc06f6d26c4bff77003bc1c107ffecac4e74bb958e6087c2c91403bc2b693625ffdb82c8a90484729bb75ef8825330382856e22496c7fe29238e67b12ab0e8,0xb3bbd61ba449bac4925ee0a064a83a7257feefa4fffec148a2ccb715a695da6a4d897feee090e083ff0da41b4d16455fbaedd9943a4123b428aacb628dbffb70,0x9d2e705393dbba62ae296620effe7bac77ca94b152acb64ca50a7b12477d06c6dbbeee090e089135aac4d16fff659a2a2295bff4daacac0a0bc3fbe25df14892,0xe7052906e8ca7b1ff82940bcb7fe84fedc14d60eeadc4465c1691616fff207114fc15b827ca0a4b709947d8ee9cebfc1208526c4bff077aeb89b706d3722f7a5,0x6e7ff227aedd02f62616e8485b32dcd05ec56e08adf01675baff0ce9c059c5996d73ddb6e09f5bfc8849775913ff3ffeedcb69ac49ffce7b06d372576e222aa2,0x9b7c4a7b722756c059d]) (by decide+kernel)
def stopd7_22:=stops 40 [0xa8afd419257eaa992bf554b95fa829cafd5d8afd528afd414257ea2c57ea1332bc25f515faab15faa815fa8c15faaa15fa832cafd410afd568afd5d0afd470af,0x812147f4a2428fe2dd145f0ca8a2f87fcb15e3ff58af1ff30578ff842bf554f95faaa74afd5a0afd412257a2d457ea0d52bf554d95fa9b04afd4e0afd5e0af21,0x2a84317c8890a3f8]
set_option maxHeartbeats 0 in
theorem stopl7_22:stopL7 stopd7_22:=stopg7 (stoph 332 1177 [0x80b38b69388332d12849745996e436ee2201675bda3df9b4e913425c4f7fed72d04136e9b526c4a712224bfa2092df56c059c1996821bc8ec4480b384dbc85c,0x80b380059c5b4a7c9e88a7e9c059c2b7c059d6ebfc33a7016764b69c2f682256f80b384e2690402ce13df2cb80778136f894eee209072cf626d8901671662704,0x7135c427b04ead80b3adcff8204f5dba116d0b5ec2df48ba12104f68209a720a497a4f54b0059d85a53bbe391dd08ba3ccb73417b15b835c1b7c059c5d644ead,0x2062038fb9f246900a0c469009fdee751813d83e73d12cc496624126cc4d]) (by decide+kernel)
def stopd7_23:=stops 40 [0xf0615b8fe881851fc18b0a3f825c30a3f830aa87b040c28f60d6851fc7030a3f9306146f260c28fe541851bca830a3f8504a97c2ca28be1170c28fe0a30c28fe,0xb71dc0050409dc1560051dc0220a3b804a147f000a91477001538ee680051dc0035c51dc002f4be0c28274fe0850c28fe0c29c1fc185783f8806147f06486147,0x440051fc78517c0050989dc0053c3b848c00a3b805e1477100028fe002822cfe002]
set_option maxHeartbeats 0 in
theorem stopl7_23:stopL7 stopd7_23:=stopg7 (stoph 264 1209 [0x4fb87e9b61829e2c524581f890c43f4db0d06399c3d7bf0e94067e350fb25440fc526a43f4db8ed4a5880e062a586359976a4880e26d61d218d75cb4727a69a9,0xe44e41126c4fff9b58e624ca36dce153ec5feadefe47c127b9d36ae67b915b5c36dc5885739b23ac2d043b34f76dbfb85d73fb1cc51f8fea0f58a6b225148607,0x9c845e7f531eb239b85f1601c4f30db7c8226fffc409f500e4fff0d91d241127a6fb2debb738fbfff6e25b1698fec7d25ff1ff60ab7bfdb]) (by decide+kernel)
def stopd7_24:=stops 40 [0xa3b80241477003028ee002aa1dc0032c51dc0020a3b805a14770015d0ee007051dc003a451dc002f4ae00282e4fe00283d4ee0028274ee15f0028ee0010a28ee,0x1dc0050459dc0050dc9dc2260051dc0033c51dc0050539dc005763b804a1477000a11477002c28ee00284ccee0970028ee015851dc0280a3b800a1373b856400,0x440051dc0035451dc0050a39dc00504a9dc7860051dc00f0a3b800a70770015e0ee200051dc003245]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_24:stopL7 stopd7_24:=stopg7 (stoph 564 1255 [0x9dfc488915654a0a4d89fffb4f701a95d759589af22ac4c748aaebb40531f1d9bea593dce0689208147fd86d5bdfedebce398937dfa1ff4b4a8596f7faedc8fa,0x9bfffb43748733549dfadf8081b7fd437f0ded26501efcdfffd60a4c3abdffa5996890dd36a4d89fff123585ab5f6d3a8890d89f55bdfc8f9e65a0e2d504fb58,0xfc2bb4121b72c9144fa26d89dfd815b33d155755e89dfcb6bffc4c0b910ab448d7ed45556ae62e2fbcfd721ba4051bfff40a7db5aa6d66eb3443b1497d0dd132,0x66a6b0fff0d8d62ff044ba29e9b59ea37ffe2ff56f7f23e06e036cdfff801deb412d91f3737ffe27ddfc3ffc362453596c37dffd3a548568533e01de4293627f,0xbdfc4fd088148f9ffe27d56f7fac3d489dfcb690511765e4f4dc369fff86517f4fc0d89f55bdfc8fe4f46196217bbaaff3ffcd89bfda2f57fe44e41126c4fffd,0x486e44a925e93d5e5fff8254eff60a67ddf040a6d5916410ccdfc569a24109410a4d89fff1027d4913ffc36920893d36b46fffcd14f9414d6168d61bca289f55,0x127b5890dff4b]) (by decide+kernel)
def stopd7_25:=stops 40 [0x56851f634a28be1560af0a514578af85bb0145bca3828fb382aa1fa13628be1a1144f8ba8a27c00a3173b800a0b93b8f1400a3b806414770015a0ee0028244ee,0x517c28424b76428b70c7145f52145f08c8a2f85540913dcb94515e2f228af269145fc6145f1398a2f9104147b842c28fd34289f84289f5c28bb1828bb1828bf9,0xd18a2ef10a2ef10a2fc2a453c3bca04]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_25:stopL7 stopd7_25:=stopg7 (stoph 520 1372 [0xcd650acd156820b4251f74145fcff86d5bdfc4913e895ffe7ff27ffa48224f4d3d0ffaa2c814b94b7bfa32a455e12e22a48202e22a13eefe0941b042ef826d04,0xa4a8d809ad5ce0941f88d25426c46b57391e912de9285d2b9d4d5a8a25ae9533a63aaa4c25f414692a050269d6dc4c6a1cca0d4540714020e01352b6e26550f5,0x6af551ae24dc49a4a92349f130ea6d54d5e2a5ff12e9189b6fa0a910baef5c8ee829b354aef53768d711b49a54d17ba8869288ed39cafa894226755dab912739,0x87dc3bf8ed0564f69ce5496c362b9e020e12f394b4a87e06cd577a87a0a2316a6d54d5e2b6d06249f4b4940e8041c08dba9abcd410ba463a8a26e028601372a,0xea1c1b78fe74682ef51c96c81503052203160f1fb046d545dea1c56e0316d0503a0c109af150425c8cd1d250baf35c8e9aa32054e72fa9b683010d9afa2f150e,0x46c04dcadb89dd43e4c45420cca9bb5f627950e83425d588a174f2b91db4f48f68390adaa3602262049a15b534d82279c8f48e43444c374dfdbc91fb0475544e,0x309501c]) (by decide+kernel)
def stopd7_26:=stops 40 [0xa787789e8a2faa9c7f189145f5528fe288ccaf1ab145785a8a2f8c647f142ae4f8828a27c515d97a37e28bdaa31fd116146fdc145b8618a2dc2cc517c23628be,0xe08a2f4394517d55a3fa214e0df2c1145e8a58a2f6aac7f202b41be5363f87f8a2faaa47f2028204fb15b144f8c88a27cafc517a32628bd3651fc80558a3ee20,0x868a2f96fc7f1457a5e8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_26:stopL7 stopd7_26:=stopg7 (stoph 462 1032 [0xa4f8d1067088526c6808318727ba3440246292e0583c25464828523c25b36225b6129f5b89ef818881026e2916103f36022536ce0b0583fc8268a0b410111f24,0x6041cc1f8adfaea8a5b8587de8b0d838624ee79bffcea887b0585c988b09916d0ae9856ec08f3aa294e04112ab1a20de132b20a518375e454044a9c688358720,0x1809a840d89af93f90b88ff858ac20f645c4bac98b15b391c1ae7bc884cba0725a0619828376dd471c96a0c441dc0a76e99e296e13034589c80fc3aeafb042c4,0x2ffb7ec56e47f3d7044ebf2dc7304dcdddd42e242610b17804dbc8d808989078dc826d60dd79150113120b1b90d49809039dc4209b380480c6d7058bc09b1814,0x3f0a8b858ec27108b020a85bd1081227070150767132f009118421d90dfdcb704053ec2256610830e8b1b858cde45444c15f6d0820814f709bb84cac25be4fc5,0x838626245f3cd040f2471d1009c18db7137f242084bad91e7137b671644084984f64715b88408478ce3ec44d08b71b7116]) (by decide+kernel)
def stopd7_27:=stops 40 [0x28beab11fc7f4517e27228be5c51fc7ec517e288d4af16314578a1bb2fc21c517a15e28bd1c28be1291fc7e4517e4ea28beaaf1fc21453c3bc7d4517e287ccbf,0xb0c6fab51fc91fb17648e20af0048e57923862fc91f917649b0cafab32457ca247247d8fb8a2fcb0c517a23a28bd0db145f2de8feb823f8a0892ec3345176352,0x425595e012acafab71fd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_27:stopL7 stopd7_27:=stopg7 (stoph 481 1062 [0x50b07be8a82bd61653082aa6139701f89719df154f05c593c248e888e7bc88ce681b5c5923bb85b8e60b258591c274825de4cd138b0b219024afc04e1c2691d0,0x2beaa8082576f4487042e91fbb5163f7d350fc57bc0ab7859ade8b3384598d18b2fbe9aa15e095b93890fc16bdd33cdfeef8b1d83e8a8a0596c9bb16571b77c7,0xfcea2143a3982ae60ba476d5f7552416bdd33c55bc2606db8b39901f87b35f60859bc243f15bfb15155f05d23a06e2ab6103f3602257ece243f0cc8c15572038,0x8e67b047440274e352f4592c27464267610424b6ce24764e4139f21337096e8495d9c48dc904470d0591d6e0907ff227b742aee0ba723a2c6e468821633645ec,0xe8d415cc167b2f4f317d3537f24627660124f15f88744ebc810104124707b7f56a09d5b389a380490c9c86edd1ff0e2cee48123f27247f39b4267e483fe8b65b,0xf7eaa825b0df0ccb722076ca8e8bb88392d43a688bd5300c13be474383ee3a1b15e5bc9f75459fc1be082e6c4c72096c330b8eeaf363af2da76311]) (by decide+kernel)
def stopd7_28:=stops 40 [0xe8654b70d109d2fc214344bf0d1705f868f82fc806897e1921a25f868ee2fe206897e80344bf0b10d12fc406895e00344afe41a25fac0d12fc6cc7b94d8a48fb,0x123f4907e97ab04123b9117c9237f409b97f104dcaf4026e5f881372bce547fab91fcb76f15e5ba20af19509d2fc80ca97e32bb8bf1951057801952bc654316f,0x872247d84e448fd41c891fc23e48bd20b091f6b02]
set_option maxHeartbeats 0 in
theorem stopl7_28:stopL7 stopd7_28:=stopg7 (stoph 261 1440 [0x8d2255b0c74723bec1d0affd8661712edc7e24f824c6023a900b133f1082096023e1fcd37d77af78bba7621165fd03b3080a7b23a294fe4741022acd1d2318dd,0xcfeeb8bd899c446d5f46fc7cd13a0d3ba4b82e96c3a0d3ba05d2d870d083439b04db44a8d290627257e9028d14168208072081a7453586271d43b915713f1f89,0x12d2121ae7f8848a0405a10258820d7938b037c01232631134805820266]) (by decide+kernel)
def stopd7_29:=stops 40 [0x476802460ed001091da00a04af0048274ef241165f8025b8ef2540bd002091dc103123d5006247f26244faa244f851922fc24c917a48bf4bf244be5efa0848f5,0xb8824779808824778bf882476877882476863882bc57c4123bc4127877891882477877922f40120b93bd1002477900048ef004822cef012891de009503b40242,0x8082477882414e77ca1048ef1048c1da104123b500824772568824778d]
set_option maxHeartbeats 0 in
theorem stopl7_29:stopL7 stopd7_29:=stopg7 (stoph 319 1462 [0x66f92f137de4b506ffa84c02c12c05dc686e4710303c034f01c44c7e0861689f0425277d4ff56a17477c3fa6f8918ea8e06835c1101005dc02fe103c88b60296,0x32f5ebbd7f04e4f4415fcdf06037a0914bcf517cfdb9017ec7a086f6882e02fb9bff4474352d104a0df2223881fc89e7015b7eda2206b99fdc86f99fd2d3d043,0x28526f883f8023e481034126e259029bafe445b1fd35a36511ed07bae1a240fe21be0af61a3f86625213506623606a4c3d9a27904481fcd12287317ff412232d,0x491644b907f42c8]) (by decide+kernel)
def stopd7_30:=stops 40 [0x102123f4212ec7a85084247aca2568fb2560af0a5245792f85bb0245bca3848fb208091be110123f45cc917e22a48bd241e25e85884247e882412277a21048ef,0x13a7e902460fd246371fa93a48bd49d305e842413a7e84284247e84241227aa20848f508484c4f5bc1091ea109383f4212f07e900848fd0c90848fd084b71fb,0x829227eaec7f4448b1bf70916e18648b7242125bb2245b923]
set_option maxHeartbeats 0 in
theorem stopl7_30:stopL7 stopd7_30:=stopg7 (stoph 255 1477 [0x92302970ae62b2af4f3100998dfc86c2e223f0ccb722048c0a7d059528892c9148feda4392e7f8ac91a42813a42891005dc21db123f823fa16977d26f8a1ff3f,0xade965ca24005dc67809190188405dc236d3d005dc02fe1b6061d19d21ab71faf78fc0177576d31876e3f56e3f019f0660a017700bf8014702405dc02fe0cc0f,0xd2d13ff25b91021683ee081c046c3996e44086608660091928fc732d0ccb722048c491a40d0436688a3f0e9019f5b8feb40620f1f802fec885200bf8cb156]) (by decide+kernel)
def stopd7_31:=stops 40 [0x5fd628fe4090409f62b6489f191244f871922fab0c7f2015648fb8849e1df5823f983922fc9b4917b57e3f922332bc6ac915e489acbd0b5245fd5e8fe4855c9f,0xf2af245ed668fe10a49e1de3ea48bf227245f921f32fc911597a21a48bfacb1fc394917f5923fa224e0dfac71fc812d06f921072f76122fb6122fd7247f0ff24,0xe245fae58fe3f248b]
set_option maxHeartbeats 0 in
theorem stopl7_31:stopL7 stopd7_31:=stopg7 (stoph 300 1496 [0xc379109db910224f8917013306fa7c881c820a0366fe44081a832d10ba67a7d8fcdf4867016f02191f9be805bd9c5027a6fc63af773d47e6c11306b96e410502,0x37fcb4a77dcd9bf910220dcff13b528229640b59bcff2ebcad0a3a29fe42c54054fe3054ff27ff966c1130425f19bf9cb7f220414e01681ae5a1996824109db5,0xe2cc15195dfb4df8d065fa8fc7cb8fcd82260b66468d056436ef9102244fe857e3b2f1f526022230e7a204f434cf51fe41b41097d70d37f3e4b45904]) (by decide+kernel)
def stopd7_32:=stops 40 [0x6c917eb9a3f923bf2fc82c917c41648bfad31fc904497619a48bbad11fc7f4917e46248bdacf1fc7ec917e45248bf2446a578b1922bc90dd97e4821cbd1c48be,0x2032c57d62032bc80cc15e1080caf2012c57900d62bc804c15e40210af08d965bb64982f6b5c7fad51fdb1c7f2c56c72fcb14c17a58a10bd2c5085f8fb922fc3,0x439927d2bcc13e95e109f]
set_option maxHeartbeats 0 in
theorem stopl7_32:stopL7 stopd7_32:=stopg7 (stoph 247 1456 [0xcf17937a85d2d1f80bd845e3c19c055d3fc8fcdf402aece1888c3627431f820bbb845d1d1f80959df42f1617870bc1a5e2efe0d33ff5f13abe3f1dd7bbf9ea3f,0x3fe6fe705d5c6cdfc88104462f6adc9efd1fd4ffd7c10177b02ea6137eb8e582e9e0dfae41685796d39be060e8211590d89e440d71db62e3e9fe06a9fe5a2174,0x590311cc17bb6443a084b305edc5982f66c887305ebd5c17ab06608e60bd38b305e8c91660bcfab82f36042f982f981e4446908110bcba7310885e5d92352f8c,0x2b82f7e]) (by decide+kernel)
def stopd7_33:=stops 40 [0xfaa5818df5822e18fb5814618fb58f8bff43ae5bac2a72ffd2c087bfa0fd2ffd12297f7083cb7adf1ff11079775ba3fd6d8fe41e689f1841e5dd6c8fe732609f,0xcac77805890ef00b2a1de016043bc007e95e00914af3cb0bf5890bf001fa5f8eb862dd606f07d905818fb581aa1eeb02063dc307e97eb04063b962627d6260c6,0xb3c1d64002c3ac02c08b3ac02c0cf3ac02]
set_option maxHeartbeats 0 in
theorem stopl7_33:stopL7 stopd7_33:=stopg7 (stoph 276 1509 [0x8ea17cf0ea17cb27dd110e07b617c722e798ed70442da10cf7c5edc9409660a0c42f664a1d488c122cc17af25018be190817bf085eac911d234881888c4810cc,0x4201045b13f6fdc17df27f20bed80bed3f82fae02f71b05d0b696ff1022fb617d7022585f4c02f9617c74728ee0bfdd236074fbffe445b17d30602f9e4f96c4f,0xdd81705fec9c730b82fee0b888f818593b05fcc05c17ef02fd64f90b8183817e7233a03031b105f8ced5b44704dabf69e91c760a6085d47c0bfd9e3e08991cf7,0x15c4e0bff9382246e6cb827e0626c8bfc0c3c9]) (by decide+kernel)
def stopd7_34:=stops 40 [0x5880db245405fac2df2fc414195e3ae20af20b041d6b2b083bd6041077880fd2bc914415e016683bc006aac3bc02c1473bc01e58778013d2bc014195e0075caf,0x45c7d8c5810fb58a0bf0fd785f89187e97e1fbe0bb201fa5d87ed42fc207e97e9623fa5887e97f5c61fa5fd708feb12c4bf245d05fb668feb1b34bf406365f90,0x5810d1bf0960437cb1c7f0858e5f98e842fd60]
set_option maxHeartbeats 0 in
theorem stopl7_34:stopL7 stopd7_34:=stopg7 (stoph 285 1536 [0x90dd1b011f649e54fc2e24008f84ac8023ea2e796f142cb5ed2b6906746d2b6863e7a2225822f91172e93b102cb83b08b2e911035c353bd39ef0bda84d8bb8e4,0x59121df6b3a44d755360eaf79fc1030770143a848441d139d2086c5dc449fc88750263b618bba4e87047300b1d1243627fee19408010764467f5c143fa10cc8f,0xc12cb665a7c527c8b56c75283044c1ae5645a1df55e36d3e212dd1225b4a76ff8a7c4974452744815304122727b]) (by decide+kernel)
def stopd7_35:=stops 40 [0xa3fac10b2fd608496ec9616ec9617f5d63fac0c72f882c307dd748fe3af50b71795857d738feb0217eb2317cb2317f5ca3f8eb842dd604f07d905810fb58689f,0x33e5fac10d2f9608697eda23fd7b8feda2b0bf6cf1fd0c47faf51fc75c7faf31fc82cd06d9031b2ec82c2c6dacb85b861ac2debc47faef1fd67e2fc715617f5d,88]
set_option maxHeartbeats 0 in
theorem stopl7_35:stopL7 stopd7_35:=stopg7 (stoph 245 1530 [0x8390df4f917ba0c11305330612c2181f28f217049f048750c258606ca318471ee217049ee02f03a1d10865027e7fb7ee30864f8c1f9d3d05fee2a3180725029f,0x20a74041ffddc885ffc030a646e0c0584013b2741ef913f90613c799ee0c2787313a93e089839127c11306b8293a85fdc9a0744ebd88330b8e6272dac8e847d3,0xb8e80c1380ba2e068087045ec10985b5c10e85d0cc1b412ccb411ccb7]) (by decide+kernel)
def stopd7_36:=stops 40 [0x2f4e6cc17b6023f8a8bc2fc48c544bfaff1fc546bf4bf6d31fc545b4cbf1512c5e8a8d62f4544c17a2a350bf151085e8a8842febec7f5856a5fac1392febe47f,0x358af1216d52bc486c24af1213057890d42bc48432caf1210857b6b8fe24258bf6d51fc8e7416e1aa4725b91cd8393f60a4724f91cd42dc8e4216f6063f9cd96,0x1210d52bc486c2caf1216d72bc484b15e24]
set_option maxHeartbeats 0 in
theorem stopl7_36:stopL7 stopd7_36:=stopg7 (stoph 320 1556 [0x11239044362ee209e4104d6019b05dc4ce9108b9fc1418ee02b27b8712117410f7112393dc756411c99d22267fb755c14a4e87b886c177dc05e27c7509253e20,0xb5c9fc373ded126d3a2ee9da1d10826021d0a52c8ee19884ed40e442f7106624199ee1c104075c41c043a5df825b51c3df07f9ee1c49bc8e886b96e4151c04f7,0xcc4f9868bdd08ff13b68393dcd894c48891ccb53b0751665a840dd1b1b50ba93bf5bfc86c5dc6b88149130f44f7e5]) (by decide+kernel)
def stopd7_37:=stops 40 [0xc7fb191fc3dc424b7641ee5b86387b97d62e3fd8a8fe2f21ee57c60f72fac4c7fb111fcd07b93f61e3f93c962bc9e6b15e4f260af2790857890d8695e243a0af,0x31fc47d74cb71531dc54c7f11f1532dc47c54cbf11f2c5e88fd62f447c217e0047caf11f0c5fd908fe33e1ee5f88687b97d63e3fdc0f72dc30c3dcb7b1d1fec6,0x4047cbb31f1bc47cc7cafb2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_37:stopL7 stopd7_37:=stopg7 (stoph 370 1574 [0x353e44086d1a219884c44648a6a5cb41ee48b19df899eea3efc7304b82cda2c0fdc8c995068d428427b8908e6247310ea49989c887410d717b88763aab884a62,0xf877056c0c6c6c44eff05221ffc10fbe5c692d899efe58082466db03602588a5bbe1644a08663175cf7360898209262f7424086dd235098211b23c4cd10d044c,0xb110b7740833109a51e0904478244a12216a5a109b124b8f0484a8191803c888cb3045228f424a4881df2232d2096cc4e45ea14936275a4f1136c42502223818,0x2f24160876940820881b0d463b54c100]) (by decide+kernel)
def stopd7_38:=stops 40 [0x167580adc8ef009391de002723bc020e477000ff2bc206e47ba6e44fa60dc8df0a3e45d85186e47dbee45f803c12bcf04316e65e58bd32f405f8032f2bec947f,0x22dc92791776523fe2e45dfee45faea8ff64e3ff2344f84e468df19c8bb181391f6a3917e3963f8e5842fc820e46d8b9f22ecb7f917e00f723bc800e47580e41,0x1e8982f4f44217a4391636ee7]
set_option maxHeartbeats 0 in
theorem stopl7_38:stopL7 stopd7_38:=stopg7 (stoph 287 201 [0x9bdbe09ef15e5b25e7b6f8ed7fd6908c7fbb148ca8900736bb153e31f6416c3411d5c831667463ec095f8315e8c63dcb98b25a35c45a2017cc8d22ccb48e92cc,0x206042da64fc05274427e85d8d213c4649d6f86e03206c89fa5025edf05fe90b8855f8c9184647dea191b244862dde8c8b8644c8643c9190b2119070c8181652,0x646c6c7e944f8660c8981119b13e7d2a1937062325e40c8784446318e1d193728f1192b00c8581d13193311e2192b0c83863fc5b40e82dae4fa08c97864ac03,0x101c8b3edc1030e35c18d31667d280a0e1a667d28324611188e80c8f8176342]) (by decide+kernel)
def stopd7_39:=stops 40 [0xa215f98b17e8363fe60a92bf306b95e10316e70317e98313ea8313e14618bf3d30a12ecf4c217f6563f9e9da2ecb24274bf205925f964ee2fcb24c17a40f44bf,0xa57e60a72bf305095f98b15f984ccaf097cc57e6ac57e641b2bf32b195f98c15f98215f9ad15f9ba15f98e15f983a4afcc13a57e60852bcf0ff9af15f9b715f9,0x199594afcd65]
set_option maxHeartbeats 0 in
theorem stopl7_39:stopL7 stopd7_39:=stopg7 (stoph 326 1614 [0xed408e65a39883d1237e018069e0ebdf01c82471775789b492da7630ca354be9f0e2390520eb8838bb89f0474127c121d07d82398a3c89c91a128c101ae20507,0x89178937125c00d8de91d22256f8e65a47486c4d25d27889b790be4acb511d223fe06be4d1ea0ffa7ac42608b601c7745b0e081ad84ad42ff138252c8ee19884,0xafb45eaff04f5cb4b3042b1dcb31094d21f49e19888e949cb32d12224b91d2800dbc1996a1037c85cd8bed425c00dac1c5fadfe403671b17712da7a370fa124d,0xbfc0ddd6f88]) (by decide+kernel)
def stopd7_40:=stops 40 [0x84f8bdcc2facc47f213101bd3104e3f8456617c40a58afac40a57902982bc210295f9959cafcd65e57e60912bf306a95f98f15f99c15f9bc15e43315f98324af,0xbeb3d1fd94c2decec7fa530beb391fc466617d30d13f0a613f31717632617632617ea2617d66e3f856cc2facd47f9960af0a59857b0985bd998ff306849f1759,0x21730]
set_option maxHeartbeats 0 in
theorem stopl7_40:stopL7 stopd7_40:=stopg7 (stoph 285 222 [0xdb206598336e2cc19b3644398335eae0cd58330523fe94d1ea0ffa0fe419a70cd193a1212710e8433109c10f8ab825cb61d3316449f20a7c9e882333e13f4a70,0x8ce5921d0c432d6340e20232ceb6b96e440e43620ce39098ce19dcb3066fd5c46c48f195f3b8edb23c362791035c195b2660cab8730654c3989027ebdd0810cd,0xba4688da51e39131036ef91022b41943640e20481bf03880d7066bc32f677493f959065dc0838d7065cd5c7719d31b9ef6c53e866ac32de770673ce87177044b,0x373684ed344810d]) (by decide+kernel)
def stopd7_41:=stops 40 [0x99bcc2dc38e617d6963fda48ff3055c9f105984f970cc2fae4c2ded1c7f197985f5a28ff3046cbeb431fe60d19778a61778a617ffa617d6823fd9f8fe67b30bf,0xf470eff478b7f540bff490bf33b985b86dcc2f95ac7f984165f5a98ff30224bb0cd985dda88fe1cb30be23f985f5a78ff33617d69a3fab48fe2b7309f191984f,0]
set_option maxHeartbeats 0 in
theorem stopl7_41:stopL7 stopd7_41:=stopg7 (stoph 215 1631 [0x3109b662659833364cc19975710e8662147be2336e4bba031106214c1108331391028cc49660cd9936833b67509719d7243b9136a0d5a85d0e84275c11afd21d,0x2c29e701ae0d71098840823ff6e007160ffa051889dab21a1eeb840a59844b9107fc116c3303a660ccf8330a953f0146d3f40a30500c62ff03836442659884f3,0x34677d5c1c86a005]) (by decide+kernel)
def stopd7_42:=stops 40 [0x2bed547ff4c0b7f47021efe826cbf104be57953882bfd041073800e52bc07a3c7380f411677802fd2bc07aa07780f490ef004be57802a72bc07a087380f5d0ef,0x84bdb5f17d2f45f6717ad05f4bd17de85e9c17d2f6d747fb5b1ffd322dc212f96fe821a35e17a086b84b592dfd045c79fa1810f3f43021ef6ae3ffa0ad2ffd58,0x683b25e9c1d92f45f6d94bdb6317d2f45f6d]
set_option maxHeartbeats 0 in
theorem stopl7_42:stopL7 stopd7_42:=stopg7 (stoph 226 1656 [0xc040efc1f4e87f9722cdf5202077601ae01db8b30413ac0e9d5c1ae01d18722039f1b137247107d5f053b2e00736f48e07661ae203e279a081cb80e4c471c829,0x94ccb742204c4259884113cc401622b621866644f312198206a457b80a58bfe026a8f12cc56ccb0e1986a1d04812cc421a09a0817cc12cc10fabe3b12cd3d113,0x32243312093cc46d704b3cc48116b988dae24f3120]) (by decide+kernel)
def stopd7_43:=stops 40 [0xbf0930d12f577c313f6e6189f5dd0c5d8d9862ec6cc317ea0317d6e23fb21ad2dedbc7fb6d1fc6b6c15ec06b4b7b6b1fcc87a15e64270afb691d92f6d9c764bd,0x4c2063d4e049863f424d0063f824c23431fc1262031de126989f541264faa0932fc28c24cbf4018344fe4c1a24fa60d12fd506893ea8344bf1170d12fc28c344,0x93085b849f42f4e04997a12620af0012657dba862fc2]
set_option maxHeartbeats 0 in
theorem stopl7_43:stopL7 stopd7_43:=stopg7 (stoph 338 1666 [0x4e748c68ac1c5dd27c101a273b6e31a23065a203888106824789a149979109ae608932c44c687c6a23c686c840b42c1310e9e626034362cc1a130660d0b8135c,0x38fa34968fc4d865b1d1a3b0d138691de8d2193e21d0d1a2b0d11868fc1c4420cd068ec9f0e8418e41483ae20e2198346e01b50bb8d1991ef6c468bc9f13b834,0x4ee1a6f0d39ad2d81c0f0d6e7c8e86ef8870fc69bd6e700ef571071a6b47e813dedda0d1b841a2f27c38d338698c35c4f8d2f90d2d81a575b0694c349e770474,0x756820411ef25a4703cb0ee36c5d6a50c1a8b210071770d8d3dada1a6b46a38d4583f046a1c34de05081e38d8d39bbf11ffeb96a435060c10efa4e8d3f869ec3,0x15cbaea1c2d041a8f672d880c7b21befd470b66]) (by decide+kernel)
def stopd7_44:=stops 40 [0x7e146f8bf401839cfe4c1ce4faa0e727d507397e1461ce5fbe0e72f4ac4313e3d2189f5e10c5f88c862f8804997e12738bd681265e849982f424ea16e12610bd,0x7c80bf0b17c5fbe1057be105f807c5793d8de11f063d4e3e0c7ebe4018fe08d7c18fe7c2031debce18af27b0c57af1862fd33e27d33e2fd53e27d53e2fc45df1,0x88f8bf68f8bd7c60bd38f8bd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_44:stopL7 stopd7_44:=stopg7 (stoph 409 1700 [0x7cf9ebcb0cb602e677ce9f0a944b40b0b943896f2076a374fa1d0c3a1c96d20eb821d0a7dd0429038188425981c5ffa0b735dedc3310711a27982470e1db5871,0xa030ea34d7120935d6c5a401970079e4824da085d10838fb58a77fa4030389eb492bf491dd2fb5c690be4f7cf0046b061a927ca9524a4dbe2d2ee083642e8717,0x4b8b2c577305038bba17e589929e28922c113bfc4868250a01eb804d32f8b10ccb50b0cc0e09050b72cf2d388abf2e1cd114ff528172ba9ac0f4d5daa5f4fe44,0x312d4b41f7f8020e0113db2b0dba8f7e6d2110808f840a1f72248fe6af4330db5203df9b57d2260a12ebbf427fa0284d002d64a34a74af4d57e5cd8c0b40680f,0x999390bd6687a80d025a9038d7ea6bb69ac06ac45a96903db242]) (by decide+kernel)
def stopd7_45:=stops 40 [0x618ef0a34c4f851a60c6faa0a30c6fa64b327c28d2ccbbb790c4fdbb8627d7a4317a72618bd2e10c5f3e09d2fc215f17ef9c17efbc17e41f17e192f8bf7db8bf,0x5f851842fd1547f0a3b45d851882bc005195e18bfcaf0a30c5fe778e6862bc28c73431de1461aa1ee1461031ee19154bf0a30d68fb3814618fb0a31018ef0014,0x45ca0cbbb7d0c4fdbd8627cbfc6f0a30812ec28c284bb0a330]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_45:stopL7 stopd7_45:=stopg7 (stoph 362 1757 [0x888419a6bc38a0c1c96d20eb821d08849ae0a0e8720826b8910e8501c044c4c69ae34e44e82f9179657e251a413fbfc3f969efd2468b7cf78d257e3a251a42bf,0x400ef3ba4125d3f801de36ec72a01022c17749f746416c14402a69960bb885a704488917fb8ee20d81d2561815f54fbba417713e0884cb42c38ea45dc4ab22c3,0x56c741f60822322f23a9125e87fc89011f05d389e4763b92f3d497003bc07de47b9a0969f4842eda06a7dd1dc0b109f1d54126c45b1600b788e5cf8caee9f1db,0x42c2c12de41b5018a25f74388e41483ae20e2adc8e81a07eef5301420bda687b8717749747d5788a7c1]) (by decide+kernel)
def stopd7_46:=stops 40 [0xa93e2ca96a57dc08627edfc313e36e18b75f10c5daf7862ed7b4317a8a218bd0e50c5f041170c7b9c1170c7d801170c77af2862fd308b93e9845c31be98a0c9f,0xfa60952fd504a93e96e12a579c58627cc2c313e78316e71218bf165bc578b2962fee147f165405f8b2882bc35c197e2ca8031fc2ca989f1654c5faa16527d325,0x1012a57a1e8fe10a18254ef8818254ef4018254fe4c12a4]
set_option maxHeartbeats 0 in
theorem stopl7_46:stopL7 stopd7_46:=stopg7 (stoph 309 1784 [0x71c96e412cc480da872204d7107110935c4071c8209ae087425b2cc0e093e02c9851dc12c6dcd2a74cb2d85d08a2b6a0ce295d682d507c89221db13e6fb8711,0x483ae20e29774890389420517f45dd3e0a4f48343a44ee198368202083f9a9f1d13e249124db4044c332d1088b32d216a5a7d8896e934455c10e830720a41d71,0xffc8d467f90441fd008665a0890f89c4b02c2e4581996941fb76a97d3e1c443f9108121cbc8658838a0e416082b680e182f77157e5c388e41]) (by decide+kernel)
def stopd7_47:=stops 40 [0x831637d5040c7baa4018de548031bea823431bca80063bd52627d5260c6faa6d927ca14316f70e18bf4c96e4f84284a95f10254af2c12a5f85484a95e80254bf,0xa8213ea8411ea8011ea8013ea8322c99ea8444319ea830ae9bea835435d5040c6baa3818df543831bca870637d5080c67aa0018cf0c8b257888862bc30ae97ea,0x12e4316eaa713ea9a13ea8c13eaaa12ea8212e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_47:stopL7 stopd7_47:=stopg7 (stoph 393 1804 [0x4866652fb28a53d20a163582248203a43048a53a82599dd2188b224d710710d641b4441831986a4127946a095eae279252a8255845c04cc1f04140a5333d03e2,0x1df85a14f68e482eb8ad340b13c25ea825fa4bd2c01571a0b9c8aa8972fd4dbba4a267db0c22f2803cc51774d61c3c0b04b73976f395df4a486ef888b77c455c,0x8ab43310ef8755825809860f6c815dc5f9ff41438ef8bb8a36956c7741483a891220133c90c77f317b1481a913510969dc77c0c730100c233fc99ca41545224d,0xe443b90523be7bc44562747bd5a244db13af788101cef8e43e51ccb7211282b40d12d2131d4134c44a54a00abb417d9484a91d512e64a9bd25216a204cf01ee2,0x12e62347224730dae23df0172d000cb8104c1cf7c04104488ee9133faf7c44b14b7719fc5d6a1c103c0816104]) (by decide+kernel)
def stopd7_48:=stops 40 [0x74c18df3234c18df4c20319e0130633c4e530637d30609d37d306f06f904c18df0974c18df089831ee8ae18bf3230c5f858a60c6fa61018ef009831de99b6c9f,0xa6304f844c4fa6b44fa6e84f9c4c4f874a627d30823d30827c02623c02627d306dc6fc44c18df4c1aa1ae1130635d306b46f9c4c18df4c197ccdf4c1ae24df45,0x260a727c285313e982a49f4d389f68989f0d74c4f]
set_option maxHeartbeats 0 in
theorem stopl7_48:stopL7 stopd7_48:=stopg7 (stoph 337 1806 [0x7ca4c2881a241f0a95016d3de3886140e65868b5ee09f0c731c1628218e6189e50430135c84712c8100c742dc7e08e2390340a0182d7c441f108e219210e2431,0x42004db2033491438ffe7be389613c5406239c6771cdf060e6d8b64ca9f945565839ae1a2c17b827c30b61628142a7c31cd313ca0cb2a1c470e6791aa8084604,0xb63a063639fbff9e624ef1cef1a19839de34f63b8e7f873ec07f22b5de0e779ffc109c84f92f8e7b873cc2ef10e778d06d0473ac858239ce1ccf5a83014ffe07,0x3a66774fd7164f65a3ff8874bc3a5603524fa03b41d274be0e9193e03a3e03159121d035a093e071d1b21d177b0744c2063a1ef7059100e85801631688741c08,0x998221cc4218efb8e44599ecd406]) (by decide+kernel)
def stopd7_49:=stops 40 [0x1ce0035a3bc01c0c77804018ee004ea57800c13a77800850c778608b2fc006dc77808818ef008031fc004063b933c27ef2627d36e27d304093e156989f88989f,0x440639c434415e00305c9de032063bc00614739c01e0c73800ce0ef001bc1de400063bc0064863bc00608b3bc0067863bc0062c7784b800c77800d50e700103,0xac2031de2035439c2080c73880dd0ef382031de804063b86dc40639cc]
set_option maxHeartbeats 0 in
theorem stopl7_49:stopL7 stopd7_49:=stopg7 (stoph 345 1869 [0x5a5f143e026cf7a78208ec483e5aef1229905ac11389f04917257f1ca4ca170e414f30a16b836899a8386998225ec49157b4910203689013b1a093e69ec89449,0xf4985a55b77889d222dbeed288a1742c7de93c3e2913d224141f06c5ae0a5472d123179010ad6a1a9404fcef9048e26d67289e29774a789b4e92d85c8da95d62,0x4ebe2272ae354010ec08dae0a72021b8d043410cc8978fe260902bbc2a5b607c8bac3e2293a110f883d2885c2d352859c5e4b47a54f913d17f443f5c4ef12294,0x296929220528efc111c5af4a096d471215888b5dea0886043f1a4328e41238ad28a1241fd0808963436292d8023e276a090]) (by decide+kernel)
def stopd7_50:=stops 40 [0xf0bd862fdb747fb8b1fc8200c6f200d38fe688031fc110063d8454317c4100637c2200c7b8b9862fc454317e183c4bf0b10818f70811a18f613f0c5f080c58ef,0x4a18af3814a18ef381be1eec0316e718063dce06f07d903818fb381aa1ee702063dc304d97e29a3f9c14d2fc534317e4123f9c2092fc30d093e2ea189f17b0c5,0x15a18bfb8f1fee347f0d60af381ac1de1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_50:stopL7 stopd7_50:=stopg7 (stoph 385 1908 [0xf9ee938b48570aa08ce10c3a41f7c0d2e2d2165e2fb608c60c041dbfc02c117c6dd4ea540ed9bfc48741822d840189645af7c14d61dd285754d3aa96843af8a4,0x91870177aed8a735230b6b8838792d04866070cc0e0ad23155b0eb821d0865996a967bd16913f03aebaeb32d21ac852d6a6dd639ef87a6b0f11477f87e090a9,0xc2aa13f7fc3a7dd390c1aab51161d23ba44139d3f89621b074c0a8bb8660d7ee88ad4b2fb32a09c61df6260abc8b232d9dfe4aeb41c232a1741447bdb10c4ee,0x963b8e985512e5826d4a8275a99701410201332bc4b77128bd2c74c1a89579b28bd2c74c1aa113deda01a6536277054788e98550e21774abcdaa2cb63a61544a,0x57ad2daaa15d8d6413710305dc4732dc88114b62d1ee6e4aa5360a1d88e9855b43dea92691626d5]) (by decide+kernel)
def stopd7_51:=stops 40 [0x3dc2065c79840cb8f7181031e6302063dc2060bb3d94040c7b06344fc20c4f865c5d8c0c5d8c0c5f840d68f73310c5b8d2862fdb7c7f2611fc984317e15a18be,0xdc20609d3dc2142063dc206707b840de0f7201031ee1921031ee1036e3de2040c7b840c58f50818b1ee12e1031ef582063d4206346b840c68f7841031af08206,0xa418bea418bf4bb1fee4c7f1db0c5fdc8862]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_51:stopL7 stopd7_51:=stopg7 (stoph 362 1947 [0x6a1774dff47bdb1aa54f89dc4ba467bd438bbabeddff4f86ead8e919f1504f30516080e2010cc453546d41d7043a1825b62a09de1348c685dc31940d368e9187,0xa7a8a96942c147c0ab22c4850146c22772cfeee90fd2545deb05174fe2478f4754a0300d3c1c431201a7b20710cb76a97d3e1c77c3590527ffae20e239954a03,0xae0710b6d6bdfc81e0ba2c014cc20057c1fafae452c348a4cb72d0297bdf3618a44b22c480a56057be083f59510d21eb505b60a4e1ffa6b13140523073c9410b,0x15dc8528305730815bc221d2358742eb705056b26d89f82b3a7f0158cb38a4157c09b2f8b265905b652e530544ed52ed6a09ac31bbea0a06f7c506290d2209fe,0xb43c943303d72df4501b5075c10e8725a074f83a75d436470380af61ce1d229ac]) (by decide+kernel)
def stopd7_52:=stops 40 [0x862fdb847f0c3465de20c5de20c5ffe0c5f7e0c5fa488febf63f999862dee6c7fb991fe2069c7799e862fc42c317d72e3fdca8fec8316e1881cbf5fd1fce847f,0x63f981862fc30ab93e20a189f2018b1bf70316e49218bf0b30c5f9db8fe1f23f87c862fc65c317c32e18bfb9f1fee747f3350c5b88d862f846c317e5563f955,6]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_52:stopL7 stopd7_52:=stopg7 (stoph 406 1923 [0xefec157e2ec79c7c5c80cb40d156c3f6215ba108663bdb8e624db401dc14d954a2f7704d0972a6a1c429f0aaa8ea1040f2263a21268ad0cc4db10c4ee08e8701,0x3c96e4245c818ad07c7ce871063e3656c74301ecb05a210e0f638996d12fc110210313b88ea422085d03285b47311688241d707d435c10f50fb101330f8bb3a6,0x6033ea20f939311f234bc311d2356c31ed73ba0333ea199682b501d71018204071ae0f67840754b9131501c0cc6aa051a72d7f505870818d51b5075c10e84408,0x38818e4b693ffd7043a107b8c3e664183e5601b684033df77493e1c40c47cbd6c30741edf021cff06b8ada04313ba4e87041f2b071edb0f6982254a51afaa0b1,0x415185ebda82db89854e5b15a6bc]) (by decide+kernel)
def stopd7_53:=stops 40 [0x2fc62c7f18b0c5fa3f8fe64a18bf3d50c5fdd4862fc8ec317e1fe18bfba71fc9447f2510c5f8ad8627c644313e1c618beba51fee8c7f1c30c5f89e862fee847f,0x2c317d7623fdd78fe18224bb0cd0c5d91e862fc6a4317f75a3f9488fe52218bf14b0c5f91f862f88fc317f7563fa2d8fe8b618bf3390c5b861072ff6062fb606,0x156862fc8]
set_option maxHeartbeats 0 in
theorem stopl7_53:stopL7 stopd7_53:=stopg7 (stoph 330 1869 [0xa0eb821d08f738afe84a82dd9028c9941020c109e41b51a1983e76ae0da8dae2130b4b69075c10e872241821306d468db369d0f9b81e252da129c6d41d7043a1,0x1c3e8e38513fda569ea8763c9fdb0053c3e661eeb0f2780ea95028c77ac3b1655aa203c3eaa556c3ae087428450fa181de5c89dc0d08a1f3f03c0b90474fc036,0x1a82e580c4e36c7bfdef415450fab81d8507bec3ea6f7c88765c93f6c3ae0874203b264069f40a3b7ef915710711ef702df85269aa205c708fa781eef0fa5817,0x40eb9ecd56c3ae087423e1643a8e14ff505d30700b08a6928d2547c1c8750c2a02a0b9e0cd454d2d4418fad8b69cd652d8089c1b5075c10e872082a31f0309e8,0x19254ccb]) (by decide+kernel)
def stopd7_54:=stops 40 [0x7f1c7344f8c1c72eeedc7f1060af0820af08dd25bb73982f6ed47fbb31fdb947f2cb6e52fcb2cc17a59610bd2cb085f88e862fc36c317c1b618bf6e31fcab47f,0x2083b8007795c032083bcf082bc0082c7780ac20ef1140af002281de90415e012083bc0201077001b72bc00bf95e003bcafb838e5bdde8ff8871cbbbbb1feee4,0x4820ee0020c1dc00]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_54:stopL7 stopd7_54:=stopg7 (stoph 352 1796 [0x1f6f0660b660d662077310887dac87c4c20bb68cea287d9c09e283e1e1d4f0fb187d7c0bb61ccb20ffdb85b43a9e3feef1b5075c10e841d4b469505d706940a3,0x65996966083b1f7f07a8dabe21d91c4cd0364713c7dec222101b0d1132382f181119fa0433119fa07ddcee55712cfc46d707dbc20fb99d231f6b0a11cc467f5c,0x47dfc23f26108ce3f1e03503f16c88fc3843f06f440d122d17b4ad80a23e711ee735037f1f36afab6af047da11fc7247c46fc4c65fe82f3811a0df866223a13f,0xfd968d707e6c947f63e8329dc2deb83f76ae0fdb8b307ecc6808bc768d847341faf207eac87e9c81fa30fcf87e6c2b720fcbbda1f780a07f9786602f5909e234,0x51f1c85]) (by decide+kernel)
def stopd7_55:=stops 40 [0x3bc800406f8041b8ef0080204ef0ab0080ef011101de91017e0104e3bc006ba03bc008a97e003c4bf0b1485f80c820ee007841dc004163b80561077001140ee,0x1fa00d13f08013e43a3f80185d80505f50e85eb758fe002b4be0015a5f9e385f8808fe03e16e01816e72817a71217a0026cbf00802e4df3c80bf0081e1de02f2,0x408b2fc004dc77808810ef0010b]
set_option maxHeartbeats 0 in
theorem stopl7_55:stopL7 stopd7_55:=stopg7 (stoph 338 2023 [0xe3fb230041dec4c7f5c8064b087f4c223e268ce9c73c7d0e477238205ef5707f3c1ef222ccb4722441fcb263f8ed7eb9e83f8640a407efdef226b8ad1b723e70,0xe65a11e682ce7bae17c89e440947c7fcc5e307fcc6f8842624d01c550f821822f60887fbc3fd64e8ff387f6d1edf0afc7f9c25cf78ff190fef87f6d90b9bf785,0xb05c07edc6fa400e20030fff87fed911beda16f5c4276a04732dc9ed72dc8c42134adc14d03fee2d971dc91f4e27915eadd723e5f2259c564014705c119d38,0x24036008b1706f32ff1fff5b4f0afc809c8805c20266c85c1bbc0ffd8808c1f201f0a7c1201b100b81fbb1bebbf210098733d200f5a6820626ee21d1cc4e5ff2,0x4fac88ed7e]) (by decide+kernel)
def stopd7_56:=stops 40 [0x60274ef301165f8031b8ef0058c1fa6ae3fa138fe7aa16e02f5439c5c47f0118be0118bf6ed1fc00409d3bc0042843bd100087b9e085b80082627380bc10e7,0x169c77d09c57801c52bc019e95e0042cae00216578010929c03229c0322bda1e2bc010395e0031cae0018e5780c81ae77800d72c7786bd02bc05df95e00f1caf,0x3c1525780bc12bc019995e0344e3bc0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_56:stopL7 stopd7_56:=stopg7 (stoph 430 445 [0xd3c80fc40764093a51001880dc2f0e3c80ccef200f2f15202f24202b0891013b5e101180420130bf2268200b1704fa21f04fa2788d0d6eaa8f0807c084f227d1,0x857e1b821b131d105a683ec4ddc533109da090278812d5c427da0a13c732d3dc8409eae7a47204b099dfa13eb9681dded0553a4ff900393ed204709021880ad6,0xda1f4e9e812e0687ae5be2040da743985c109da089b046e47608d46d3c8811102bb22741506109ff5a2756804d5bd131cc56a1d8665a598219ed0814c876bf33,0x73da743985c109db5c5904db7c91f39b8236813b11bf5ed3ab72e699fd4f5cf50082134f038b92786d3a1cc2f92d04dc46c8f3444d2c0e2612746c506e204b86,0x39884fae5a1b2d1ae7aecb3107a206cf62640be1dc816d9d5a20e837a6d2c825c36d04935cc40d7e5d6]) (by decide+kernel)
def stopd7_57:=stops 40 [0x3a77d008b2fc050dc77a4d05fa2485fa4705f90485fa40812be2242be5242fc9347f0090af481725fe4485f804813a77800854877a408b2fc024dc77808890ef,0x97edde3f801972f800cb97e4ae3f8011b2fc056dc77808958ef4671fc0622ec07e2f807e2fd1502fe83c2bef502bc8502fe5502fc0502bc60c7fa01725f80a01,0xc32dc0059]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_57:stopL7 stopd7_57:=stopg7 (stoph 367 457 [0x1ec16db0c5dd27438390df21736afda84b8512a4efd6fc14e95e903b81de9c7c81cc9f221f69cebd206f2206b10338818c09d284752293afd47d39d20afc0ba4,0x80919051938f904f8209b0834ec354825cdf8231ff7224e3e41162e412651876fa74823cdf904593be442020877a41060207b0a35460aaa3e9c7cb903f88c748,0xe0c967020af2f41034e414e2ea79430569055bd019eb5bec04a3d6e6fd06df1d59cbfa19940b5c56822396c829c08187a21d48433138bdce2f57a57ea3e19c5e,0xbc1081c9ec109823de0bebd149824f9d0988baff20bb5be215fe42e105b807e2cef13b474b31d077da5c43f861f8703e8ef1105d9105bb224416606d2fd024c7,0xb230d5205b0233e44c7e3c7]) (by decide+kernel)
def stopd7_58:=stops 40 [0xc025195e01bc4af00386579e0a72dc5247f9478b7004d65f800b52fd1002c6f9e2c5f802cf0ef0178b1de4001637c016dc77855802c778ce8fe00674bf0170b7,0x3bc030995e00cacaf0097a578023b2bcf04095e4000409d60056c8f1910047803372bc015f95e0064caf001c657000e32bc8055803acf442bc01e8877805792b,0x8b2bdbd47f6f31fcf04597e00f6e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_58:stopL7 stopd7_58:=stopg7 (stoph 417 2033 [0x4834c0628dfbc1037ef201f0620419e1d0832c1061820bf0dbe82bf20cb64770b9063910618dfd25e277e4b63a224f8b77e7ae277a5de1b13e0417e15a934167,0x65a4720eb041ce4e044649e21071ad973ccb720a13c108a8c2f8ed41d8c26957e97b90b906db1ea83afb3906f921320db09841aef51063837720d70101183e08,0xca20f721d9a107981dcd9083bd9104207f8c1b91d81065807f6c17c6ea0ede4e278404e013310738eaabe55c72a0ed62e9e2ff07675be0afb685ebbc9696609e,0xef26420610ed0ef1b4410440434c5ea0ef63de876964b44089efc8698c541ddc9996d72d111c2c1c236084c4410eb4077363350441fe4ec83ec086e2264106b4,0x75c10e87de4104457e3a09087abf127a6421e42206332db7cb52762470210b7a420e012ddbe99842064278ad20ff1a91b841161fe72c5aa0efe1de9c441f620,0x5fe0c06b7c457da2f5d8]) (by decide+kernel)
def stopd7_59:=stops 40 [0x7801f52bc037c95e01bdcaf0044e57002272bc00f995e008acaf0033e578010d2b8008695e0325e3bc05e195e00af4af00382578e98fe0041cbf01b0be01b0bf,0xe5e800872fc005797a00717c00717e783d4af0853c579e0912dd11e2dcf37d97e4de78bf4531fc01e2bf21e2fc01e09d3bc00429e3bc05e295e00dfcaf0055e5,0x4625f801392fc20c7f0010]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_59:stopL7 stopd7_59:=stopg7 (stoph 465 2083 [0x1705e87c053908fb22be1b0b5d8ec1d12a5b46d5fe02b6823b51c211b108bbdc884c2d04345ae4f782f8e8246292e42e5c421132426671cc4e42e670053c1713,0xb96603c58332d4203c9803e222e6cb441710787030788e016e6f41abc0284c4e80fab4105c0507d3105c40f26212710918df507c5e87f973d060b0af86c579a,0xf88ec36d107d5f43b007a77a47212f1a06c4f15b901e8c084eb882e57e1a0d41e7d9109d73d23805c381adc7ad9899095b21055931cc47a0c2e1342a83cb8b3,0x332d59134bd113214f16c442963d20d721012310a38850c5b13e81507af203e0a6170725a2c822790449d07c55c12e1b6a69382213f109dad829e09c84dc4266,0x72e5338104f84e28b94215f242667030cc214b0e67a060428e020af0412e1060a689cce0610a18d13898665a84fae1a093d3215b10ab8c94854c8d573fa83d98,0x859c268ce3bc4c4f04151816289f3da83ddb222163242]) (by decide+kernel)
def stopd7_60:=stops 40 [0x2c32bc008e95e0036caf0097e57803bf2bc019f95e00f5caf00416570020b2bc02bd95e00f3caf0011255866802ac037e95e47a00af003525795b8fe00adcbf,0x78ef00e0657858807067800f12bc013f95e1620121de1620021de00964bf08f005d8033b2bc00fb95e01c04af00dfe57804c12b8026095e0186caf0094e578,0x2e657802df2bc008a95e16203219e012e4af0b1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_60:stopL7 stopd7_60:=stopg7 (stoph 456 2132 [0x5cb4b30722526a260b13bc284628820955b6d41f0c9dd710844962105de9451ca9da0b536ea83df902b5d888e42d64025b4827ae244e876084f13603189e7b13,0xb32d47b2cc2eb996a101f2d917bcb441712380601bd06db098880505a17045303448b83e5885bdec5ef100458baf7d9ef15f342e0bd0ff83e3905b57a740bd77,0xc39888e183647ab98990bf8b3110589d0ec12665a813df68ef6ba8030623810bdbd217701b1378549e82173083b2914a6d950177e457db7603e881d40ff83118,0x5ada4f447ae1bb53b2fe91c77ac80c5e4027e21877a0927062b2218302778277725ce0e472c3e7960e8a2412bbd3e329c4a03eeb8836d1cc4095f882fb5541f3,0x7ab62c9e9b4bde5c13f063b572d0b82473de80d8990cd85796d1bce81548e0c6ec84326219727045989322c864c9c126624cc591390c391ec18cc6c218f2610c,0x27045]) (by decide+kernel)
def stopd7_61:=stops 40 [0xf0080254ef007901de4002033c02008b3bc0201b93bc44c0203bc0067a03bc0200a73bc0050a03bc0201373bc0244077800880ef0083a1de003a501de00a14af,0x128e1d600e503b401c4876803890ef0072a1de00e043bc01ce8758009b2bc01c0e93ac00d091e2ea008f0178e578049f2bc0742bc00bd95c005ecaf00802e4c,0x1cf8778060538060578038c0e7007181de00e783ac80038758039d8eb]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_61:stopL7 stopd7_61:=stopg7 (stoph 432 2151 [0xb5910bde5be2ed2ecb8921f4f828fbfde6d281d9737ef0b8225ef1272bd9ef5ec190c0325bd4937efad16a831fa3a453c3fe8a5249ea47bc489283477a45ed04,0x2799691c0c9c5be852447690e4b724704484834b116e4476a00458ff8329845e5fd077fbd35c3403f5d1ef423b503e2278a12059966fde08ed48cea29f832793,0xb56f754974fa27d4a7db1369d05c1f7c24b32d1d8941be1b13c88104b1b535c766516a5bad41f6c39883de2902b5da51ef1169bad41f5d5c45bf69ebbae5a598,0xb99c77acda7408ba53888030e00187029c77826b85c109b645884e27048030e2feeff507e724730b8ec4d3a465f5fc7e4b2fbf5535dabdaff7ba83f193b12af,0x5698b2d80c38126d29d06639624be4b413711b23cd1e1aa0fd60da71debde2c586e205cb0b86db586d3a78979]) (by decide+kernel)
def stopd7_62:=stops 40 [0x432bc026195e00e15e01c17a1dc002b4ae0015a57800ade877003828e77803c70ef01792578bb8de705dcaf1011bc008095e70404af006825780f8538039f0e7,0x282b80280877005057803d68ef2002d1d60255a3ac024b477800968ef0084a57803312bc00d295e03a683bc050e8768049d0ed016ba1d601bacaf0179657803,0x30ab0030af003021d6006043bc0040bb3b8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_62:stopL7 stopd7_62:=stopg7 (stoph 584 2185 [0x541fdc112f8896c9c5796c3728b429c7d17383a83f98d91278890d5898e61703644ae1377224b0808ab8841792d0082e0aa0fde49e44a6224f27111258480c38,0x1b226b17089bd6d2781b4e842c52eb85f25a246cde0aa0ff6418f64cd91298891c25dc33089ac5d67049c444ce22631e62161640a0d161b4c6b0a5463e3b2fc1,0xe42e999682064e08a3c205908a2c450e11384506421d913f889ec5b923844ee15f0d823b15e088ca9cb72d852a599691c0897c2177713225b27844e62d88bc16,0xa10cc11228f7a5b5c2e45160cc8f85c4c8a1c44eef72142d715a8b7111c8f89ed2ea3a1dfa1b1771ae47faef4ebde81cb2e091c8a4c21b13226b1749e21125ad,0xefd095614d92ab49d4f40ebc2453e22a7213c48a8c23ccb7d114f8f780a840782e1016122e9045360807114b8f2edf42bed82049bb381a84018127659969b11d,0x778cf917588b9c2353b22e3116f848b6c45aeb48a5c48b95ec703af0845a608b3d908b2d90237c116388b0c457e22bb222b7115988abc4556239e8a36afa765c,0x61233f2233b2708cdc2109e2317115582333204232f21232b1b232711918231f0918d88c5c011bef40ecc2462608c3d908c2c460e2303117f88bec45ee22f311,0x81f032b844c8d9c08449614e11b18061c08808a6cbd446be0926a5c77fa840d8235b046ae233f046a6111a788d2c11a3938876466e008537a463622af0fa468,0x1046fe237b2237711b98236300c384846de56845363d4054e4fd4b1a9a11b58b9eefd5]) (by decide+kernel)
def stopd7_63:=stops 40 [0xda002163bc25c0043bc0560876800cb0873803447800868cf0010d1df08011f0800433e10008778021d2bc00f095e00c15e0021839c02e2ac0045c758008b8ef,0x3995e00205c9de032043bc00409139d1000873800828e73803c10e70011c1de002783bc8000877800c90877800811677800cf08778009d8e70014210e70010b1,0x13495e00215e02315c02315e01bb4af0019611677807072bc01]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_63:stopL7 stopd7_63:=stopg7 (stoph 648 2220 [0x38ec4330217c6c5dc72041980dfa84f12df4855b9201721ab9ea841193b04472e2393011c788e2c11c386b810b6f48c7c912728919b9047061b6466e08572517,0x43bc8eac08470e108d1c9c021bde9193922027e0f91d7bd364756b627086b119192474ec810cef457c3617c839111cd123a311cf8779ef047611cd8b80431bd2,0x6234f119d8021dde91959288efc1ff7891d5823bf084756238b11a5821cc6d36d3c3e208eec476e13827bed0104f7e4429cf79fa84138196c2027e08ecc11d78,0x76122db5b4f013f07c413841b822d70660e4f783687c8f5c47a6f46b8479e0082f2f48f2c478e03e25983e9875cfcd9b6b5bd7a0a8415877a08f0d908e3c470,0x91e188ecc46c608cfc822ac2404fc47e623ef011f5804fc168240548229c848f9c11f1847de11d7848e4c46a64ab548cbc913c03e47be23db7a6fde46dee7ea1,0x1612407278809f8900de91f188ffc85de25c8fed6c22ec9f917dada78d713845b822f711e5adf2e11665fe45e614f0bd7e247ee4478e411cfb21708af045de0f,0xeec2f08dfc5c0232de918584f11a1209804fc2447ee3708f9c0211db93e44d046f62e0118ef48c1c2481e0fa008b1708c309181ada7e44ef04e117e22ff0da48,0xb9118783e011a6b509eef90477892158909c12118dc903c483e023db236ef23bf009f88e9c4746239711ad8906c482e4f1bf2bd0d4233c107e065f1199921f08,0x171b683e213c157350efc0f8de9b1022e213edb42f5cb404d822d0408027ef5de01164e11b63fe46264fb490ec2486e24231209ada79219890bc1fae2b7d3846,0x84f0cc2fd05423ac027e10dd07c11de7bc11d8bca5c0237de91c0ecc2084913c21225902810f5c17207c4f112238910c2bbf8e07c6f490fc80da4f04]) (by decide+kernel)
def stopd7_64:=stops 40 [0x2e4ef2000c1de00c0459de00b183b40563076803572bc021395e0076caf002325780a812273803d50e70011750ef0014350e70062a1ce2e237801712bc40c6f,0xa42bc0067a43bc024ec77809490ef0090b1de12e0121de2b290af0090d64ef5850090ef4940af0049a578048b06778022d2bc0116a43bc052487700a490ef006,0x440121de012383bc024f077900090ef0019290ef009022cef4837257867]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_64:stopL7 stopd7_64:=stopg7 (stoph 425 250 [0xeb44248b64fc848ae4096e4f487ec07c40ebb93c10bf980516c4c5423bc0cc6f4407c10d8248a648b8212d4ff44142627407d5a02081fc884b80a2b8d048f27d,0xf7d70918c5a83704361710047bad34411e6362ee227421c86c4468880916d6d703e1f17c5789e2713b42e489e243f7b68922985fe48962f5f922f95a59884479,0x40e247b170f424dc28be247347c882c0bee0667048ee026ad68224730dffa84978c7fd06670dfa090f3bd5a12378b491ac04858919c93bc241c17afc4086607c,0x8c2248b5a00e8ef40251c248eeb4921c6fd09431635568123e026ade89849060093f0db36212f680e4f424ec08a65c89ac2bcb69c91fc21f63e8b828be091b04,0x49564ef91080929de90418248311cf891ec44d60881c9a8f86617097b0441e247f04bb904946f4927c8926c8925c7a8b84b98bfa84938427fd69249939247824,0x267824cb2f5de88e8c498e6fc264cef804c7904986f722c89c262c824bf7a49764496e24ab0925997aef12e495e6fc261c9f8270983025e3e12fe5fe8afc5dfa,0x24d31]) (by decide+kernel)
def stopd7_65:=stops 40 [0x613b80681373bc33c4dcaf00584dcefa026e57803952bc021495e00dec8f25500478037929c00ea94e00754af1593c5780bcd2bc0240b93bc06448778049a0ef,0x12e02b19e0119caf0079257801a32ac0622ac0622bc07e2b807e2bc0500b93bd100a077d00952bcf502bc800a07780a011677809540ef003065780bcf2bc0501,0x7092bc25c03833c008d95e02b05c99e02b0459de0033eb1de]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_65:stopL7 stopd7_65:=stopg7 (stoph 512 2357 [0x3381d3c93c369d0e617c9688dcd8986298d1146303a5849d1b141b8812e1b6890fa4e9e812e1b6d72df10208133e3febd483bebae273d84cd9054180265c27a9,0x39cb94269cad1182fa9d1b4920970db4124d73106f857e5c51cc13464c568848352146f03abab89098169de9c483f92d11b9b49e7e68a3581d4c27ae7a80410a,0xf89f5cb4528271de821713f09c3215fe1e8565c26fde8800ef5b4823bcf7a372e0135ef48e023989cb7111cb573026adeaab52386cf626904bc829db8a3b9dd,0xc2e49e5c8bd08e920bbd5b57a765e79563aab43f7e5746aa09d7213fe2f4489609413a6f411de858ef9709cf2066f07c15a8bd7d49165e56c7ad8d509cb00cd6,0x41c89009b116a148304f393b048a04e0a77a4330452b75cfd6aada1f125c51fc13c64204e07ed0df2215ea4860352e851ec13be4891581f11da35577ab43f582,0x16449c1396627beabde0812d10259712974587bef45d7fb176fa0bd7eb2171cbf529096810b5d477da17c8bd77a0d1de917b]) (by decide+kernel)
def stopd7_66:=stops 40 [0x8019d2bc05c29c05c2bc006194e00924af001665780c826667802c26667806ef2bc038595e01314af0032e57001972bc012b95e00cd4af09701a0cf0970078ef,0x595e00994af0016a578015723c414011e02f44af0014e57802bb2bc00df95e00b84af4400b19e00b04a9de00f163bc8002c67802c11677889802c77802c14e77,0x4da57801892bc5bc6f1491bc00a495e0251e39c013]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_66:stopL7 stopd7_66:=stopg7 (stoph 568 2383 [0xa05aae5a242d16e44e23de8b311662f7a4409c55c1c88f7825a271648e83de0820822d124e80b04b5796d39e80a6bde0a43827ac23de9996a43312694f49d20a,0x4fd93bc1128deb829de05d703f681b166ae7e68a47827dc08900f8ef425c2d10177a46b108c145e51402249e291609f30efae271248e2b6505de85096faa665,0x52e0b0fa4e087eda79bf7a05224f7e4287c4f1481f00bc85108f7996316085b976fa0bd7e26dd24bddd8b765c51bf78209495e83bd0afb617014d66aae951493,0x8848148529c15661cc41ef43b4b25a4b2a3414457bc0414a30557ab88b7c2d7792d2cc10cc149f64b48e9ae19f50b410149b06c4d108432eb3dd2504525c1406,0x9a1afd414f4bfa81965c52ac1586ca00abb1b1129a1c86e07c2e3bd7bcb4107054b82156e068311c13ea44f487d2bcb8077819fc2be6d3d5e8b601de05e8ec56,0x810429e01fae2c883e2fb42e21f17a1fe5c052dc6856781a3dea62111008a5253c2e07c4278917eb6a29660acb0345805bc9d3d394bc0280fa93c14af0563938,0xd89a4a78822201720569]) (by decide+kernel)
def stopd7_67:=stops 40 [0x62578041d2bc33c254af3c19e57803c19e7780bd92bc05eb95e018e4af0014e28e73803c14e7380bd52bc05e995e01c3caf00e1a57803072bc017495e00e0caf,0xaf00de6579e1b92bc8001b93ace14011e86e008f0062253803112bc021a94e00accad00566578022f2b4011795e2260341de01b3caf11301e0eb2022600eb008,0xf54af00117a0ef001aa116778008b1473bc01e08b3bc037a95e02f6c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_67:stopL7 stopd7_67:=stopg7 (stoph 464 2410 [0xa5982799691d34a894e69d527889b65eb96e4341ae20d138985ed12ccb47f89c2f682599e91c2b2dacc06930dbe0a01f53f715d829760adb5715aec415ae23a4,0x54a0a0354e29960af71bc815deae2b4111c372e6d5fb522e47c2bac0d2e23a47aec3311714c30573ab894d3a44fe45490f502e0daee15dbaa297e0ae308ba785,0x49e65a214db058188e160e0494ed28508213965b410440721a0a6b92236084eb928b6888e0ee614d7057f80d896252765d3a3696412e1b6880533c15f64e3bd2,0x21a0a7582c5c7bd0ed2c9688113df90d0539c16261343b4b25a212416b90414e305879f32d4d3c76964b440881fc86829be0b0b09a1da592d10920d5c86829b6,0xc89e23bedf5ef457e6516dbf6d7e1be3b126d5f537a8af2ddbe672cc02d09e222ed4e6a6a46e4e2a0b5429de0b1b0ef4e19693aaa7b542694ef76964b4104407,0x13a140b22376fa2f5f8e4427776ecba]) (by decide+kernel)
def stopd7_68:=stops 40 [0x94af00582578014b2bc011f95e0074caf2003219e00ce4af2003419e4001e3bc008395e005b4af01b0ae01b0af0078324ef0087257803cb2bc038895e00c94af,0xb20803c77803d7ba778026f2bc01379e3bc00d895e0114caf00e02e4cf4401c19e00f383bc017595e00f34af00e2e57807152bc038995e00f783bc01c395e012,0xf05c9df90f15e0321e3bc01e09139d1003c73803cdf677]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_68:stopL7 stopd7_68:=stopg7 (stoph 506 2425 [0x65412958b9ca41d44bde56174859b935d7ef085aa2f401162fdfd41a6c9ffbd5f057db369f82f7227014f30591adf42bedac8bd7639969660a665a474822da70,0x53fc167e10ed332d4864a87ff1719514fb059d92094eb4e942ef45d0b11f7a721aa802cac6c44a6ada0b3711c15f0b86e9d96821de0859381a7c4704fa912812,0x68662b5d88542c47481b134a4f42442e9422aa0a8385ef11da1c913d402c32d5e5b1de5f2cbc7d462a2bfef06df2e2a060b4301f10b178ed1e88a4b24515be5c,0x8293b48248248d6b0545c169e04e087d22dfc881188a17591de2a260b4b08760836d043b0cc4474a2df8cc43fd3896ee278a44abcb6086d7aed38a8782d1c999,0x83eada74d3d29c14882b65c4f1d893ab72f3d3baa22e22a4e0b5b24f2e2728a53941ff1ba8a918b68dabe27da804ba8e950aaa35f410985a2a3e0151b05a980b,0x2777abe1fb60a7a16892eb89e8d152089cb524e553caa9958eaa01f152f05b193ae27558215ab22693fa2275a1149ebd2da2a1659d6b4e22a560b5f0]) (by decide+kernel)
def stopd7_69:=stops 40 [0x5e01c74af00e3657807192bc00a38489ce02f7caf00b2657805912bf204a95e716008f30b0047803892bc01bb95e010f4af00876578058f2bc020f95e78c5caf,0x4e4af017c657801fb2bc026395e00f64af0045257ba1bc20c6f0010657a20190cf0037657800872b4004395e002bcad0015e57801c57001c5780be12bc00fc9,0xadcaf003fa57802b52bc011895e0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_69:stopL7 stopd7_69:=stopg7 (stoph 647 427 [0x9736af89da9d9707f0b7f248e0170ef41adc39968991c02ded5c153705bb8b30b96605b5ab8ad40f2623807c445cd96882e216ce12c8e016e6f529981f13c2d,0x4d1e1cc4e2a960b971efae07d3102703e9333d149e7e6aafcb8aa382e4cbde0a1313a3dead0104f7e4425cf4550c171e06bb0824996665057e5c54fc171625c7,0x9c5bbc0d7e77fde2bd3c2e0bd2d2cc3720827a22697082e2a9e0ba357111c9a4c8b63312b6b81f35332d49e20fabe29d9700b9f7a47212f1a06c4f15b902e6c0,0x42e9c0d86238135dbd26b704d66099bc8994d95ef250b224c7120d93c4e2effbc13c4e4d5e0bb7135589a9c4d46269f04d36099ac4c9e13c905def0509e2662a,0xc1756362136d93049e82edc473de4dae49e4ce60504b0612d26d304d9e4e7bc42788538136595fa936389b0de84b0611214f93df6a4ed04d7e2e331515570afd,0x4cf6026eb226d71e807c908c4d66269b2704558c177e0961c2abe0bbb16617c89e4caef78246c52bc506c09b9c9d120f93c26e3136f8044e12678907c9e80556,0xd32408082bde998a970156f1a179606cf7a988996d9424de644dde242b2789cf7884f124e2de6156b05e381b2cabd41250f2724d300fa121392782ace0bc3260,0xbdb11c9c1c80d89938181050202f5c137f898ac2df542789170409f2215a9985c55cc17a641f2d105c48e04df6f49bdc1996829de8408e607cd42173d55c106,0x3227bbc98bccc540b86c07d49e0abd82f8d5c43bcb30b8abb82f7c08779685c1]) (by decide+kernel)
def stopd7_70:=stops 40 [0xcaf00b3657805992bc05f595e00e34af00b8657802592bc05f495e010fcaf00b2e57804212bc05f395e00504ab08f0055847802bc05f295ec8600af01a02e4cf,0xbfbf31fdc7c217f7e23fa227d2fc813e97f289f4bf27d305edf78fe887acbf203d65fca1eb2fefb47f4151fc7acc17a3d610bd0071e538038f2bc022094e00d9,0x37b50b71bd085bdfa8fe37a70]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_70:stopL7 stopd7_70:=stopg7 (stoph 485 2495 [0x4271313878b938593995cfddaacb150f8ac382fbc8778af2de4125e7a171de091d08dbe5d0ac182fac3989c447596a87786c5796cf141399c055fc17ce0f4482,0x6238212fef2d105c42fdc0dae2380601bd06db08353bc13da84470a1d29f289c88a816751095ea8562c17e64ef22152c09c6c8405027170244d40f85a55dead5,0x2ccb47314aa85c567c181e11ef56a0b80458566c00c188e0b0d7d58aa1bf7884263bd27a09c7c2043d42c6a0acb9f32d0cc159306038b30b96605fdab8ad40f9,0x9c0fa4ccf45279f9aabf2e2b5e0c2721cc0f86da9a4f13882d041041643448b8ad58308c9b33282bf2e2b4e0c1f3e67a182e23860d90665a8d8264700c130213,0x37c0123091861399873231139784cdf10918e862344362ee20e74244e4e3d27231395ab8815eacf5c5e9b17712d9393844d9e8875215688d1c84e46040ed1040,0x2b884ed51c17d02139d81644f20617bd1ae5a2c82279044d04e6e56c74127c121d06df0413]) (by decide+kernel)
def stopd7_71:=stops 40 [0xc1325f6018ff8023fa2081327b842c1327e9a09927e104c93e30264bb501325f5ff8fe15a1325f5fe8fff0264b7601325bdfd8fe37b7f25fdfb8de97e37a58bf,0x78fe10e1325e85784c97a38264be35d1ff604c97d81a3fad08fe88b04c9bf70264b70c30992dd94c7f1970992fb02c7fc091ff104c977f8264bec071ff0147f8,0x3bcb17a1df58bd0ef9c57e0]
set_option maxHeartbeats 0 in
theorem stopl7_71:stopL7 stopd7_71:=stopg7 (stoph 273 2511 [0xc3b253c048d05a0f9161a50bbddc493e8483de2f451bea7152aa22fe881d983d10d3b88ea42064eb6b96e4408213c106c53dabb8884cbe4105024c1104b10a4,0x2390fbc1cb2e2031a7e93cb8a018c03bc187eb5de2902ef06b8877d708b4205de0825efc8810661b4277da8ba1df6a110bb6a369dc6b884f0f410987b5c8f369,0x120f55573135c7aaa2010d0cc4213cb3109e2f404dc80bb68444f062e0b4e269d00c60960ef86]) (by decide+kernel)
def stopd7_72:=stops 40 [0xed3044af107ba57943882bdc9c7f10689f107b657897882bc6082ed1a47f7251057b41b72bc5fcb17ae463f877bc2bdc847f0ef3a72dc3ec770fb1fc3bc3ecb7,0x5c415e41620af10456578cf882bcf7c415f70416e16620bf7291fd324415f884177f8417e8d63f8e2882bf04e715e20424a76820424e76420a768c841cec8415,0x1de2fe578833f2bcf]
set_option maxHeartbeats 0 in
theorem stopl7_72:stopL7 stopd7_72:=stopg7 (stoph 285 2026 [0x6fab247d71269ec34b30d461620d7c9d8c475c40279868251e3989128f0275f04eb6413ab8275313a79084d8985c78316d4313c01e443a5983ec8f0720820934,0x4cf2d0a8c7dae249a5988d141a3fe44279128f04a3c110440d8db23d099b4088db5330446888f2cc36b88dae24d47bed1a8cfeb84ece0cc144781a5a59892cc4,0x21a398bd93bb909e4f62621cc418ae1fc9dcc84c330dc891cc3453d2c9d8c81df5c4688d12d109dbc023ef6029e2c276b3a81f4]) (by decide+kernel)
def stopd7_73:=stops 40 [0x20cf1182e579a6882bc5fc4163b6b0bf883b5c8c415f82a20af10e4257883a729c3bc41d39ce1f620a70fb105787787d8839c3bc4163b43beb083b43bc6dcaf,0x51c10759c0820ef3823a1d62026caf2d91bce16c95e4100833c2201077a011d0ef28510578b9882bcb7c415e22a20af101e25793f882bc460d95f83220af4ad4,0x47c29ce08f873b01053b010579c6020e738c041de40e083ae]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_73:stopL7 stopd7_73:=stopg7 (stoph 367 2024 [0xc27935711a02223c33109e19894a3c09e3c13c5904f0e09dfc4ef640c7826c4b71654317cb0b8f33fae13c193332390508249a04efe0cc496613bd8b3128b30d,0x83f9b22caa7e1704b6008f847b40825b0481a88167ae13cf8b315717b277723dc9ec3443984155063187f277323d41858835f279b013cb83d9e887311a2967f5,0x9edcec9ecc8104110362843306dc509863d8d0d84f5e109eac6e4011f641145554fd0221de6c022c4f4e202b15d648ac7157ebe3f893d1903fa590441fd00ac,0x68f0441103636d1125a3ccfc128f0814f304d8097872008f89eac47a0b81b422011f1a67e1984f6e041028207f09ecc023e0ba8f368047c6af721be6c12d89d7,0x213c27af0251e13e1827bf244f7]) (by decide+kernel)
def stopd7_74:=stops 40 [0x2c20839c41a23c2083467841068ef84208f8410419e1041839c2085c758c10558c10578c0820eb181041dea0415e8d220af3431057884c32bc2b4415e20d04af,0x82bff082bd1ac415e20b183b6b0830768ed882bc464415ee4e20af1062a1cf18415d18415e69e37882732bc20809139d1041073841058ed0820b1df582083b43,0x11b105784bd61067883c92bf1082af10]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_74:stopL7 stopd7_74:=stopg7 (stoph 373 2545 [0x433175ac1b537247d71250e44808f82e263c480ff589c89363c4869b57c4011f0841fc0ecc6a23eb902d4d0cc467f5c85aa084106c12dd095003272b7111e090,0xb885df0954dcfc057c1b04b545f1606817afa4ebf928b140fe18deb67bc467e1658660881b5c4a664475110012f28f081525211211285112023e07f0c6b02722,0xdfe44fa5ea81fc31dc689be60e4133f1481968de7ec5f17596c5c2c18e623c4f102b4ba56a07c35fac7f110b10cc1fca52bafa4f4120ff5c41983fa102ffea6e,0xc1fca5ea84e444808fbd88ef862b13d44204942008f82ead89008f94ba56a8534451dea27a866431535f31573284468661a798c588efc0f9c3f89e9081fc0f9d,0xae2412c41989020025e14e7e92c]) (by decide+kernel)
def stopd7_75:=stops 40 [0x881072bc5b4415fb0415e209acaf2651057880b52bd10c6f4420b19e4041633ee0829ee082bc30c414e49220af0b31057b94882bc41613333c65c415e23620ae,0x1fce7c7f13f39f2fc4fcc17a27e10bd13f085f95a882bc8c4415e27220af4c710579ec882bc8a4415e2021cad1010e57857882b42bc415e38415c38415e88a37,0x4427e4f89fbc2fc4fc29cbfc1d]
set_option maxHeartbeats 0 in
theorem stopl7_75:stopL7 stopd7_75:=stopg7 (stoph 306 2573 [0xc8f028047fc89e0b878322c6898a41fecb1de05ebe0ae62371cfc0b075f409b42198877c3b53520967e5982213eb8a4b14ada0539524c8aab90d3cc4d712f7a0,0x891004dc19561fd28f7cb1dfaeb13f0bc82e360ca73be8047fc89e0b8b8328c689ae6233f419361fd28f4171327e8047f3df5c4b3f08d6a8324c3fa51e801de0,0x1d030e2429365fa483535433047224f303a9aa22522fd243a96a233fae2ae21ffc73121fd28f4cfcb30441fd00b8f8044f24502453cca2d28004dc91fc4f82eb,0xb748b32c0377c4530cbfc82197f90508182ee2198191bb83b1]) (by decide+kernel)
def stopd7_76:=stops 40 [0x2ec2de7176d02dcbb0b70d72ec2dcc17616e10bb0b772d2ec2df084bb72f1fc2dc204bb0b7885d85b85097616e10bf72d1fc2ded17616e1d25db95982f707c7f,0x257b9a8fe21f78af10fdc57887c42bdccc7f10f0a92bc43c35caf08e625ba65982ec2265976882dc9b0b7785dde0b72ec2dd4fcbb0b7c232ec2ddcbcbb0b70a9,0x43cc15e21e10af10fb457887f42bc43ce15e21e1d]
set_option maxHeartbeats 0 in
theorem stopl7_76:stopL7 stopd7_76:=stopg7 (stoph 328 2592 [0xb048df8069d134448e60609a24474420ea01430fb04108016309d042e0d71640c4202761d1cc0c7427f418243a3a8050c3ecb688e19881402c61dae0886c5dc4,0x18660e4123896620cb31228420d03142d25d77c404d10c74b306b81883509df68441ba013b09d13509e6062744d11ccf693a0b88d13a390349a2491c48146eef,0x1b17712cc0d7bc5dd09424b884116f8665a20442692e069f71080b18f796e44c043a101b50d717b42ff0d7cb3109da81c8835f2ccf41237e]) (by decide+kernel)
def stopd7_77:=stops 40 [0xf0c47fc2f1fc236c15e14a11a57b008d2dc23426cbec2d1ff0ac7f3b13057843b12bc43dcd4af10fc292bc43f09caf10f0a72bc43c284af10f7332bc43f094af,0xc5417e11a389ec471fc3fc234bec451ff10c7fc411ff0fc7fc3d1ff0ec7f6411a5b84686397d8723fd208d2fb0dc7fc351fd10408d35c235717630234bbc331f,0x44832fc2c421a37c2c46043ec2]
set_option maxHeartbeats 0 in
theorem stopl7_77:stopL7 stopd7_77:=stopg7 (stoph 343 2599 [0xa2ec6966145b810ed70449348f1d3dc1d1027ba13f7910219888e79883ae14598330720fb117b410423dfdaffc9afa660e40cf78ef5cd7d08666be84b827d6fc,0xfe412c62f27b4217b06fcd89a0390a31c018e5cff65e162398515e0cc28c30e6228b314558d0a2fc0e91e9621919a9da1d10312104471ccca3dc73044763a84c,0xa028df1a51b6031d28d714698a33c51960c1f6804b7f221d3da10bdaff1cc4470408013b64406084eb89021b748dc86c113348f42c3d899aa58810d0f791020d,0x2147587df28f34608a39d3f9477a328eb0251cec884a38d1b9150428c72108658]) (by decide+kernel)
def stopd7_78:=stops 40 [0xc7f1cf0f12dc73c3c4bfc530f12df1447f0f19c5ee278fe1622165fe268fe162c8b7681e25eb427f2f43c4c17a4fe60bdc4b1ff1247f081e25e840f12fd20c7f,0xba3fe2d8ff8b23fa66982bd334215e7c260af3e10857b9d842ddce4c17b8ae3f971e827f1547f7371fcb8dcdcbf2e3305e971842f4b8c217e1e2e09f1cf1dc73,0xc5f1fd914496f8]
set_option maxHeartbeats 0 in
theorem stopl7_78:stopL7 stopd7_78:=stopg7 (stoph 219 2616 [0x904f7c55bd73df41988f7c331204b313e71678eb82271066147d8a3dcb2147d8b30a3dc09f31091ef814798978e94779d7ad81505a4c9f7c0cda74511a3df048,0x9ef9189023988cff221d042398877e443a0843df3cc429988b33df111881027bea73109ef88e9660820851fe11dc9fcf7c544a2eb55dc5c8c196607225188103,0x2041b9048f1342d9]) (by decide+kernel)
def stopd7_79:=stops 40 [0xd88c7fc691ff19c7fbc50a5b842852df1947f1730812ec5ccc17e2e610bf6611fc5ced1778c63f88abc2fc808a93e22a14e5fe308fe8ba3f88aa2e97e22a10bf,0xbf40b8bb088171f6310176302203ed4202fc6147f185085f904168dbc6f1fd33d017e15a80bfc6d1fd0582bc295015ec1016e40e2036d004d97d8d63f8bda02f,0x101ed97e25e80]
set_option maxHeartbeats 0 in
theorem stopl7_79:stopL7 stopd7_79:=stopg7 (stoph 305 1915 [0x874208b867b11489946521e7442520e8c3290b2b63a520e1f60e449d43ba4eac89e412dd20041c9ae09b17710cc0c17742e818712110041c1a52010722903069,0x25ef6f9102148d83dd3b074f6833108f7ee8291b7b0f729170848291703ef910fb07dc1570868c217c46d3e02c60867c021d083af82022c89871424cc0c43ae0,0x992f7dd027ca40d1a7dd97d237ffde313e5246121af5bcfc8bd949780a4ac84c43a8b64f4621ab2961d71b5a865f90194958a49c5246491cc408a47c9010d3b2,0x53e0949d9149b82933268086dc2428d09420028629275b75d27a710d]) (by decide+kernel)
def stopd7_80:=stops 40 [0x398ff8e23f904138df4010338ef39d1fd9202dd9202fda207877906880df4018e5f3328ff49017d49017ec063f904060df6631fc804406f85084407bc20880df,0xf8ba9827c5d4e1366863f8bdb1297e2f6dba5fe3b8fe1ca80bf6071fc3fd017c1fe80bfc751fc82008136cafd017e1c680bf6051fc8055a036c4f5017f8e63fa,0x1678f670b3cbb1a1304]
set_option maxHeartbeats 0 in
theorem stopl7_80:stopL7 stopd7_80:=stopg7 (stoph 259 2634 [0x27e52960ca54deca53c1756457214a58f7915e5b1d041980c96c9ed0fb064b1ee57a86528e2947023ec0c49d12c852861db26a069f7c4293f0629db26a900691,0x28c33255afb825b88f6171149fb2463b950452cef76e52ce45d12b56c5afbb5f622ddb8e614ab8a58c844b652be48bab1ab6455084a56c8a54c1a29571b294f,0x38e94bd84ec0a5dc82973076cc4a31d42ea55d81c331d5a9694b7b21b0d045ec650adbfee6746fd96f95f9eca59d2957208914b583411a452d6253ab9612a541,0x1157045d3abb03a4086edf220]) (by decide+kernel)
def stopd7_81:=stops 40 [0x4a1365784dfc2dc26fe17ec026cb7601365f8eed82bc294774af1ddf85b8eefc2fd80ee96e76670af3890a5fdc0e92df1e47f381d360eb381d3f0f338c03a4f3,0x9c344f9c505f84dbc2fc48c26cbf09bf05d9009b2ec26e717e13750bf081365f84d8bb95e1362ee5f84db3495f8f63f84db3597e1364125f84dd82bc26ec17e1,0xe04f87bb0085b9c6010f73813c1f640e043ece04ec79]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_81:stopL7 stopd7_81:=stopg7 (stoph 379 2652 [0x8ecd1091420a5821cba970420822cba4b62a45a9624193f23dcd91e459a21b13726aab136f2171deb064fc5b4ec62002c63df407ae3a36a4331d135c11d1481c,0xee9360ef3755ee06c11dd2b38204989ace237d092e1b06dfaa4cb86608ead4b826dfa8ebd415bf5122083b93dc363b757751e0810d86eefbbb86608846d0a489,0x9629e414a4a63d754e8731714747b2a5d279c46f8ad9bd03a37d3586c1d0cc70a7dc8206c8b1dd265a49be1bf38d567036089665a49a37cd8ec4ddc442442162,0x486c53a21ef91e7b8714b368528f43a211de3e7fc8e53a9143189fbff3fc69f748908444fe00a384fb122069f7046a73f29fbaa]) (by decide+kernel)
def stopd7_82:=stops 40 [0x5bb2385fb4f85bb4605b98b057852982bd8182dea582bd8542dc5e4e15e8be3f9c2db2f8e462f8e462fc32ec15e196c0b70960af3812c1de14a10af3814a10ef,0xc8582ac8582ece76b075b0ec599c61d8f3398fa5d8c1ecb582bc294b15ec0b16e40e1636ce5c2dc30ce16f5ac15e14b58af6158b7f938b76138b7382125bb238,0x40e6836]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_82:stopL7 stopd7_82:=stopg7 (stoph 425 2678 [0x95018a7fc25d4b05022fd550bf7efc56dd1ac968bdc9fca7cc53de373ded0a79c6d0a4ed0e81a53ee7711ca740a78d910e85cb5453f60ccf0099922be3fd111d,0x89c263bf720dbee2479511840854360a84c53fe426151187311965cd04263991e468409f9adc9552fdc2a1f0150dab8542ec85426ae15078a82c540ef7056dd1,0x10ea45996a8f07526617cf5c149c447a3413c894786c4c48048fc85f22792da12e3b5c44786c123c2d0cc1ca0d1cc406c5deb91e16a34f70a87d2f2a1715018a,0x22a6eaf8d4d1d2312a3b570a8dc545ef71d8eace39854661ccf71f71e35c8c2a3b5b87b8ee42a2b642a37670a8cc81048ff70a8bc223c0a8ac599ee9d83a7a8,0x4a60cc454a62a3b21053de60545c55f712a4f3a198f7d4b9525bda74044009d82fed0547e771dae15238a90c205082f7113e15350ec78151f851e83dc57fc731,5]) (by decide+kernel)
def stopd7_83:=stops 40 [0x63f96ec3416e1aac0b760f0b7123605bb016727c9c5813e318176e7a3fb0b053b0b05b852b029ce3016735ce302093dd8582bc295815ec3e16e7059c9fb1e0ab,0x16e14bf0a7603b9c1b5f87bfcb057b01fce0da97ec03d4b7602ce4bb01672dc9c5812ec321cb76190a5be41b02dc6302cc6fd816ec0824b7619025bb9eb02dd8,0x6448fff2c14ff2c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_83:stopL7 stopd7_83:=stopg7 (stoph 540 2709 [0xd388d44c3ea3be3d422f259791db6ba34465888f1d1111f825449387d7dc0c40e45085710afb8097fd0e4afd891034fb8240a32575180547fa1cc836a9d36e9d,0x58665b0f71d4060881723a398208bfe244ea771071c8877dd09091640a392d43a90662b7213aa4d3cc5ed0a23d0684582e8900e411131e117ee57ec0eb9ee9d,0x31534740e19b614cc0e0827bdb4029360bb823be8543a8f428da51e225dc4682c94ccf71ae24d8224bb91e3a1947b8833111e850e623440a3f20d715a69e6796,0xdeb0c54d48057c87d8efbac8ea5efdd044a842e575022f87f7c45c5619a9a3a070cdf0844a3ba23c750e60704a7428147a1d4811391e2b4d4a51e36a1088b7ac,0x3a47c315344488390571daba7a958058852050585c4aa25e84bc4b33897862a91376060b25ffae2408957f161b2d8c9f9d51bf2c32868e6204058a25a0424212,0x1d1d899a9088ee45e50122d06643151390be715cc2f9c48142886d4]) (by decide+kernel)
def stopd7_84:=stops 40 [0xe9c10d2ff4582bc356c15ecdf60af743b057e47d82bc64ec15f91b60af0ed1bc3b6c15ee863f8768fe703b4af7411ddd047fc8b1fc5546fb0378aa9c2bdcfc6f,0xd1ff26c7fc991ff25c7f6291ff257a15e15a1ea5f856e82fc3542b4bf0ad785f89185697e15ac4e5f856a3097ee8a3f856ba297f9263fe488fe708acbd3833e5,0x327c7fc9]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_84:stopL7 stopd7_84:=stopg7 (stoph 409 2733 [0xe41b50ea8f4cd11cc4811091b4f22072204149e60820b0285d281062b50cc15cb05138424e86a031ec986c22c7cb2651384eb5c2e10cb1cb9047224e8894cd10,0x43a5ae008f8498a198adc0de2b534671c2cf6029b24fde43725a998adc12684c2dc48105ec439f8988adc14266ab4d996c5840a6e4011f2c8ef3e2d58859050b,0x3b8875214ad00d0e8204088f04eca5d33126398e8a5c145c3476536504763a807d8ec77223851d8ea1f62f742f75cb734330d12ccb411b0d4831ed9c012f20d1,0x322408b3f0411335d8f224086820a0d3c8813dc4d01c820c215353b18d72d04f726542354e4485a247a11856bd4ec21584ab8ad6dd280ea30506]) (by decide+kernel)
def stopd7_85:=stops 40 [0x778ad1763b768bb35689f1968bb5168bf331305b901a52ec20d297e34adbe5fe528fe273d0bfca31fc8afa17a21bd0bfca11fee742dc30fa16fd0424b765d0b7,0x2fd431597e63aa0bf5058bf097505fa80a92fd128087ba809d8f75010b1faa0d13ea0d17f09413f09417ea17176a1717e31417631417e40b5a36ee5a2dc926d1,0x50c5e5fb16a8]
set_option maxHeartbeats 0 in
theorem stopl7_85:stopL7 stopd7_85:=stopg7 (stoph 263 2737 [0x50c0ab619e6241d16620441758c339d91d04ab6d06552f712ad7566236255b62d9ee019c60ab5c0bbbae40f92348ab3c599e86a4147903a4fdbe440ce65a204,0x3880688cac0c55fe180ea028697c2afb470254d0380c1784abdc0c17a05aa4e895798abbc55c649f4b5ee8a06a9a55d623134ab9c8ab8c09d81ea55be18cc368,0x9184562e2ae33fd5014715918ac7c215818abecffd712ae78656362b17297d3e811802a681cac3c8412b1315879100d502095858314bee856068cac1d0154d0,0xfbd6de7958583b7e4b1957f9f8adb1f9aba55e634acec805faa956f93f751cf102566e0c2b330bf951ccf4acbc6cb65656cf2b0f15939fda8]) (by decide+kernel)
def stopd7_86:=stops 40 [0xf708582ecfd341764fc20bb27e105d97eb82ecbb181765d8c0bb2fd21c215e44a10afca7085fa809d2fc215417ea1c17ea3c17e41417e192a0bf51b8bf88a0bf,0x827677870842bc6070843bc630087b8c08e0fb1813c1f6406043ec6064843ec604dc7d8c8810fb1813b1e63028421e630d13e30c17e317176103acbf44102ec,0x25e30bb1860bb18103acfb31d1810fb08276578c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_86:stopL7 stopd7_86:=stopg7 (stoph 448 2767 [0x3754885c3fdd91d04d7135c4224374da936253891125fd1127f2276d6a824535a4f69d4524255c8884ea09fcf12ad869d4c709547613ada35157e29117b46a29,0x75b0429f2340971a61da81c272a0b0b34400c85d2318eb50e54032da4effe1da9a466e028601b2cd0fff08e624dc490e5524693e8cb92cd0ffb03256748c4d4c,0x9960326e2da7ddc43b591e2886ba6d5116305e141aee1d230535ba1ae6b2da17dc829369876a0246496cb2f3c8b52e1dae9150fd259620160e1da8a0bc2cd100,0x5c7ee92da7e7f4f8ea7d17fc527b1ea5e42e98ff714b4fa74720c4f50d7b06ef8a33f96c014747a48f133fbb8028e3dc38874044a122ff653dafdc4467f5622a,0x2f4fe259171e7bdb25a7d20d2d0e81b1ec5bba7dd38bf428bc887435ba890d7f1b2c3280998f63d3e00999dc9fd27dd8f19ffdd0dff1d052863fdc13f7fedcff,0x4e90bda6bba4dd7bc629f1772ff80a5d2450d831c2c42fa85d63c064ac3ea6ffdb4fba305618]) (by decide+kernel)
def stopd7_87:=stops 40 [0x41313cef0c08798c0995a7d8c08cea7db398c087d8ccab087d8c099527d8c08276758c0e108758c0e1087d8c6010f31810b1f230d13630d17708613631344bb,0x4ecbb181c2558c0e12ec6162ec6054976d06176303acbb18b465d89d8de30204bb1910bb19d8b3181425d8758fe30204e9f610a3021f63020489e6886043cc6,0x303d4bb085185d86a8c2ec63c2eef0c2ec609d9563]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_87:stopL7 stopd7_87:=stopg7 (stoph 524 2257 [0x2c2b15e38b09c46213ed8d48857fe1b625846f4b07c5826f72304f960d84b05de9609bdc8c128e7227d7241f42c0f0888c409f2c0b0890889f4c934748c6730d,0x2e97d658a93e78b11c1b162b931577804cc7b1e5856c85ddcb10c161fa7f23cf70e584e4f8ebbc78712c3b0e8e613ef9297d42b8f465ff0f72c370858664585e,0xb73f96258afad1fb95f393e1629867f4f89d14f88099addff2be34fe589e2c4b15ef97b884b0cc9f1d0af0c577ef401331b3f9621a3fdf7042c2f27d3a160192,0x81e12c6f11e58d61cc2c1364458ce2c634ff6c9f8c46b6012306c7947fbfa2c91e6a53f91e58be2c3b5a580e019ffddd458b677bfe589e433ffb827fd2c575ff,0xa2fe9a933cc2e2411b19090ec7d70b22c211d0e24fd6235f03afd433fc21643930b20c2b68146e960b863c3963f84b1ed1f6eff963b8b1cc9f1382111de7f0e5,0xa9cbfe580e45c6d349fdc46d6075da86859d08ddc594ef49fbc1651856c551d6376b81a0e2c9f022c9b164b8d1d23bbea2adc8e81a1a06f4b24c986622c8f0e8,0x95e102165b84e8807d3440b2bc80b00c8508136a93055d27ef059662e6b750d13009982caf2e6170f7049fec46ded72b183ffd0b03c2aff8204f96558456ae67,0x1b30d05166387473139ee19835c469e608ee216619d0e2adc8841a2e0b2fc90595e77d2377165d8dc85]) (by decide+kernel)
def stopd7_88:=stops 40 [0x9f2010c1ee10b183d4208c96e68c13f08c13e3b610bf2cb8bb08b8244f3441171e610b2e3e4d2e26cd2e2ee12e26c4bd71766171761074571f669713e10744bf,0xf841a72fcd26893f10f6caf1c51fd9647b67f1fd90eec87f12fbc57897962fd11c7f4425e10f76410b712fbc10e70995e5f897842c7e8979a27c4bcd17f084bc,0x21041a737e1042c6ec2344]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_88:stopL7 stopd7_88:=stopg7 (stoph 441 2748 [0x38c9640143166f8772a88c511f904d48afeb859b6408c1780366c24aeec2772b8b54b6306604365c59ae0050c59a64475c2ccb22ccf166584aeec5b1d00d9309,0x918369c4ff91276ab8ad48d2002862cf71ee21017d5176aab15a8cfbad86d1841f4b3cc59ce0440259de4465b2cdb002862ceb059ce0cc4edd716a9186cf80b,0xa5a2e02d133b968780b43c23b85a16ae1a465a0e1462198b27be099401a460725a927d06608a7c74730b38c7988459c6123cb40c39859ce1167f8b3ec5b1d9a8,0x11cc48107741c50ee0ffc4a26170d1b080c0d1dc9ec796958b43c5a4e12d23070b46c6c2d0b251e82c0717108188b47d6d7053e9d0b48c5a3e2d1b09f0057d69,0x47be200cb4dc25a661d1c56a1b562b972528c0c4f30df608b821dc802662d2f16e240e44460872d5334748c42d2f4683111a9dba4626071045e215a8da8f4cd,0xb4cc3a62950db315cf9222a303ec51c88741d5ae2950ae6c98f2065a760445a662dbab5c52a461b5e]) (by decide+kernel)
def stopd7_89:=stops 40 [0x91610d1be1066cd1be10d04e9be10d0489ae8821a35c21af06f900868df0a10868f7b810b748b085f8419b2fe13427e10413135e15e086bc209d8d78414210d7,0xb713e682049f0ab344fc4344f9a0a727c284d13e682a49f68689f08684c4d7bc10d1ae10d6e37e204346f8435d8d70a10868d70891268dfb810d1ae132c4d1be,0x34bc10e70840e5fb40858fd2d11dc213996e69e13f78d13e6]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_89:stopL7 stopd7_89:=stopg7 (stoph 369 2895 [0xa4c670a5b13fef86093fe44018bdf1dcb95130a9f1093f82018e891660b34a946206e1911b5c9a5d70d0cc340f934b01c887724c75036fc00a3927be07591d01,0xda962228284a9f9fc33459e541a3358c40372c891ac16340bef8748f9719818a4015f2433df96192cbe4e2895a542b30d4371c0246236a6c9fc3044f7fdc13e1,0xe0a142dfb13e80c53ed0099b3941499ca0a68a86e7824ea20057c00a392181c057c7054136d219128cd2861c0b120506d32540527153e16c3f7c0057dee09f0e,0x66da89b9b1b41201d2210d1f0660704d4196608916fd9ac55240d029f6090af4d120276046a7d6ad5053ecb3044598ad88431df7c880ca15dd3f5c479868602b,0xeded0cc353e0e81860b9d570448044afd4]) (by decide+kernel)
def stopd7_90:=stops 40 [0xb8415727c414213e37e10bdbc10b1ea402163742842163d4205997a8821635c8042c6f924842fc205997e1046cbfbd5821ea1435821ebf8217b9663fa26810f7,0x10bf3b51fced4217e103fcbf15b084f8c88427ccdc216e32610bdcb51fc70c217e91a3fa46842fc4f4217e4da10b7355085b841892dc414212e37e10b72e1085,0x64a10bfcb7085f9ea842fccac216e476]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_90:stopL7 stopd7_90:=stopg7 (stoph 385 2913 [0xe313dd23b3f8818e9b9fe9e96b820695826aa6c747b4a8693913751203425989f40b3dfc969ee25a6bc918b0d66eafb37d7b1af6550c382c91f912456a4fb49,0x8827221d0435c4081c8a0a9cb84bb454489c819162904274af6953dc330322c4b27b827224481b2a585b85482c959c6bd8d480a94550c012306b2d672a879fc1,0x2890905c0e1f051d520014700a030cc8f9dea92a6a028e0e1b0992a229eca282a6a1a8f0385c1555c895eca27be24ed58f172b070981ae07013dd08e64e2ac81,0x824d7e06cbf4a60a9d4935fdb0388cbfca4aa23eb883ae5128237227221d046a662108f3cc468203042688c4834cead8e42e223d118925c8f2d992e42f1f6d17,0x11db77fc31db622090e8182866088e]) (by decide+kernel)
def stopd7_91:=stops 40 [0xbc103d4e71c1085b872842dc704217a8823835cf34216e29610bd14b085fa3b8fe8ee10bf0847e5f99c842dc208397a1041cbf1431fc20a197e13617e10f2cb7,0xfe10f3cb7081125d866842ec8f4217ee8e3fba3842fc6a4217e7b210b7084525b8b18429c204396a1021cb7099765b841c5b041c5b957842df2e4216e109d4b7,0x206d97e97e10b70867e5ee5e8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_91:stopL7 stopd7_91:=stopg7 (stoph 459 2935 [0x95169f151500e2f27df10743df2053faa945679af79518430b9b8389c4714a00a1829aa93dfa2e214fc510014f27679af79517330b4d93f40717a3296a916cc1,0xe01c6ece3907247a721b27fae78a8b9d838cd903044080c0442053cd7bcaa7dc56c4750288f4464f35494fe4b7913e8417b827ceeea47a660a928877f9679af7,0x3ed47f93febc5d1c2e8615ef0721834cc1c7e262a5cd404ad6fdf4c7a40e4756895aa15a083b721a1da0bd088191e071db39a5986e40e090bcf2cb963cd04151,0x8ab700e47253310091ab822f7c01230203c17962101565047451c830cb34a732a15bafbf5d64fe575d6025662d894885d453df546a1db5f2abed5b0acf95ddeb,0x3914313db18fc8909c0e4f22eea0700c59100e47455cca97be98f42e960392d9ca2a9855017b7960e8befe40123432cd29ccb3f88186a8d0d5e06a6e00918c3a,0x925d56d9e754396c7fcbbaa6609661a223046be6091e84187055f3ea0ba98395c2d4e2f2a56810c77994381af9d505d3c1ca616a317755ec44e21d125213db8f,0x1de9d483872f]) (by decide+kernel)
def stopd7_92:=stops 40 [0x5f081c62b840e317d18eacbe3a98c5f348c5fc624f2be33a497e20718af1038c5fc63ab2fcea6317f97e3f865b22dccec216e23a10bd11d085f9938fe64e10bf,0x33057e60982bc706a16e1cb50b7105a84b8dfd42dcb86a16ecaa16ed2f5439c31ea17e23350b72d1305b9778deb4a378bcde29da16d97cd2317d1893cae8ce92,0x233b8bf0d71192fc465d2cbecc]
set_option maxHeartbeats 0 in
theorem stopl7_92:stopL7 stopd7_92:=stopg7 (stoph 343 2846 [0x8e057cc0916f40f0dae4f42e10754f72e5b0182171d83ea0ad2e57572d01591310a23cb55c09c36bad542e53072f856c4748cb45c4798754b93d1cb904b45c9,0x9ec05cee41ee30b68d0188612c30365197398f745cde2d8f651735977ebd3519c057dc09261ff22782f53cb99c5cc64f2e5f200fe44171340fac201f13c629c3,0x4d8f30ba5d5c2e9305d1e1f4d8c15f7024987f13c109e1e85d1645d0e12e83085cfe40a04049cae40f89e5cf62e73028ae15f302478122de8186661951ccf40b,0x23c4c4085d360ba5c5cde045d3e0ba8d1f6974fbd57870df34b9ac5b1e12014b16fbc828140ab5d81f109e23b015fb00c5839cc1cdef503f87358d13467f7217,0xafc2e5705d5e101f097559330dbb88249d7105d46493f3830454447893a598ad2ea75b]) (by decide+kernel)
def stopd7_93:=stops 40 [0x8e0982f5d3cd04bbccd3057b9f982bc76c284bbccb1fc76dd34bbcc9304fe639827c6fcc17b98a60af5a73057a5087397c562609f1e9304f88c84e97e40464bf,0x2fa9182fc826a9837f34cc17e9aaeae4f99a982dd34cb1837534dd549fb860b7cd11fdd4cf74af6460b7287bc57943c42bca1c2a4afccf1fca1dd44af333305b,0xfc60bd303465de2305de2305f983b92fa918]
set_option maxHeartbeats 0 in
theorem stopl7_93:stopL7 stopd7_93:=stopg7 (stoph 190 2988 [0x114780175c3647bb8d71dd210b825ee44279101a36e0bd49779cc4a3c02d330d8bb888bfe1bba5b8219895cc447de6073b8dbb882a5809a22047bf9125690624,0x114ed6d0355c0c332d48243a39968662cf92b0e2b56703a56fdcb0e21d04016b331297be0189b5ef8db839073f46e6c4cd]) (by decide+kernel)
def stopd7_94:=stops 40 [0xc17e4a63f929982ff3847f0ff305fe6f8ff9ba3f8ad9827c644c13e57e60bd193305ee6d8ff9b23fe6b8ff9aa3f9815727c414c13e60aecbd2058c1ba16660bd,0xbd11d305e86d982ff3bc7f6091fccfcc17a7ae60bdced1ff3ac7f301125d866982ef3a47fce71fcc15e97a58260bd14b305ee728ff9c63f883982f45b4c17bb0,0x58660]
set_option maxHeartbeats 0 in
theorem stopl7_94:stopL7 stopd7_94:=stopg7 (stoph 119 2998 [0x8235b31066204841c573111f598ad13903d174f545d7ca34ff0bb2d208ec5453d5a2d20bad839ec7528e62ce9afc3305f333d7f5ff3109a66251e99888fdcc0c,0x192d0b70060c3996a68bce88f0e96a833d16998696]) (by decide+kernel)
def stopd7_95:=stops 40 [0x6b9ce65a37b432d2bc35c31caf6878e57963b92fa921697d490acbea49765f524d72fa9162f9a522ba921697f490acbfa49765fa6b8ff4935cbfa458bf6948af,0x657a20c72fc31de15f7831caf2018e5fca0c72fc31c4dcafcf31fc31e715e18e2125bb20c72dd364424b7649b25b86bdc2df3c47f0d70b32fda06b8849ced190,0x25d916ecab16ed31176d0714af6821]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_95:stopL7 stopd7_95:=stopg7 (stoph 379 465 [0x704d978b8bc4c05cbcbc3c20eef24620a7f178580d8df97838f614f60ccb4bc0c26090ad80710df96cbc27fc5dfe1493b7e5df6ce22ef7177981145dde4a0f5c,0x7e0b435085dde02ef70fe1986d70bcec39814fe02f3764f6014f6c8513e0bccd93d968179783303ab41943640e13feae1795b217938bc8d9c4bc7c08bc6c1ddd,0x226906a45cd91e26688e65a5e7602f2b177f8725ba4274270bbec5e860cc2f1f01b1179fad02f1b7a0be90e441b42af37593ddb6e05dee2f4b17a3bd04bd0c5e,0x681fc0d2e9f03f88bd8c8dff66db97af8bd6c14a78ba2f5719f884df2f90bd4c69b012f4f1a6f9b0177104117a78dae089a11101a0209a8da6a3c1022137360,0x991e8bddc0a4ccb547a0bdcc5d039032f735b5c2e8b735039c0bd3c0711be8bdbc5ed6353a2f670652a60ba0e87]) (by decide+kernel)
def stopd7_96:=stops 40 [0xeb416d2f5a6c2ff3ec7fcf91fc81c424b76440e5bb22072fd905396f9ee3fca645bb40b52fd1342c6fb22c5bb22c5fb42cf0ef6970b7681865bb21332df3d47f,0x6c8b765a0b7641225ba2645b86ab22dd924a97eeb2c8bf4931fd36d917ec8424b76844e57b4bc21273b46578e768d3a57b40e52bd9382df3f47f20c8b76820e5,0x32cff2dd93ad96e9b]
set_option maxHeartbeats 0 in
theorem stopl7_96:stopL7 stopd7_96:=stopg7 (stoph 301 2888 [0x4cc4e2044e80a660820cc8f0cc45ea62e098b2091f90b97c5b217c58be1c5ea64cbe0c17bdad0bdfc0058fb8f1c85ef61124100c771337904123cdc888f8cc42,0xf13d0c65d462f631b9d331021d42045eae482e5f462d97cf812f9b08be5cbd422f9308f3ae42f90be6c3985f2e02f5f07a25f262f5b27e5cbe3c17ab82dfc881,0x1d08991e7b2fbf12f2fbb1e97bd8bedc5f662faf16c4e598804130cc10c4d04c41d105d4e104e227ed17d58731098e61a1986820db7da2fa716e697d384169a1,0xd91e26ee2b988733d91e5f864e084271022740982]) (by decide+kernel)
def stopd7_97:=stops 40 [0x31fd25da177a123fa478fed021cbd6815e5eb41c5f341c5fb43bb2f9924a96ecb41cb769b645bb2d052dd968196eeb2c8b71c1645bb23a12dd968096e926c8b7,0x6e16738bf11b9c5f940ce2bf43e717e38a102578e2c42bc7142a4af4991ff4347fd0b1fd108597e4042cbf10b0812be208595f2842cbf10b0a92bc56442caf6a,0x6888fe88b4e37ee4e2dc30e71]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_97:stopL7 stopd7_97:=stopg7 (stoph 391 2985 [0xf8b627c8ee4788bf6c1759127447a4089c4cb323cbf5c5c725b91020a8d6de42fd31b0bf3c2fca042fcb171b6f0751e843647899a234262fc706c112c85c4244,0xf201371e817db81290534bfdc5fe64e25f6634bdac9df1385fde2f672790bebc199ecb65f3e408a45d5704043a11323c36097f589797dd8f4bdfc5fce2fe317e,0x266041ce05cc00c687c85e8ece5ffe041ce17a78b40bfec1c44304ee23a9081825f862fab2f627042608102130be0c218e534bd9c909f217df8f30beec22f6,0xd8301364b431180b876e98098d040296b79c0f2213c890206f99edf1356d5f5f91f37dd123ce08c03c6a71300b11e74686170c02c39818f6342ffb5bfc953007,0x23999cb81c3315ba37272751acc01236704c59f3a4d5a5e8e0bffcbd0ce9820b734b73017180]) (by decide+kernel)
def stopd7_98:=stops 40 [0x40bc2bf4647f1399c5fb058fe10f38bd1d38be1d38bf3bb9c5f68b8fe20f38bdd938bfd151fc8040ce3ac64e715e1c738af1c39c5789ece2bf44e715e16b38bf,0x84bb2d31fff3c2fef7e2fff6e2fff04097e157f8bf89f8bffc14e5f850fe2fff30697fa3bf8bffc9225fe8d8fff98ccbf631fc5f9ef85495f702a4b7c41525d9,0x310409778a2177882]
set_option maxHeartbeats 0 in
theorem stopl7_98:stopL7 stopd7_98:=stopg7 (stoph 281 3072 [0x277d29c33a75c46e41ce909d0e617ce05c33a6216e905c376a6a836603e12474b882b40c07d5c418f613341ce5f2180d8b884959c2bf0cc013367400779219d3,0xaf5eaa31f4bf037efd09fada17e18ee93a957b5518a7c41afaa029e41ed332d056bab25a84c33231307d87d95406056ced989f382804ac6d70c09c60464e6abd,0x8744bfa08c10c21166170c74105a7bbf75ae6ae808980db368146ed717a90181f89dada8c0edead455fa30377a17e8c0cd93d45fd6aa302f5a08832fcf727ab6,0x810809d]) (by decide+kernel)
def stopd7_99:=stops 40 [0x4b47fac1fe5fe958ff5838cbfd291fc4f6b17fa4e3fa3c8bfa4a3fa64de2bf48c7fc4f0bbbd88bbc4cba5de2d212ef124097612f889bc45a65de2d1f2ed2047f,0xf859ee2fc2ac2ccbf0b30a72fc2cf4e4bfd370b32fc2ccedcbfd351fd314b13eeba3f8cbbae97e236e09f11bd332ff4c47f11b6e12ff4bc7f0e5ac5f91dd62f7,0x2cde17f782ccbf201664]
set_option maxHeartbeats 0 in
theorem stopl7_99:stopL7 stopd7_99:=stopg7 (stoph 327 3089 [0x4ec274b4107a94998bd96617040c74140d5b403fba17dd8d3310c0f52c6afa0743a00a7a08ad8f574d809e804580c381b8dd1018e89427d40743a84080c1204,0x2968525fa1988013b64f65c04482e1458803c836fb82f8e62208aabf63d7d41c4dcf606071d055c4810ccf6682133d81a3b93d120e799e88492e85a24828e2a8,0xdaa60900b2b6a2113ff257e9130423eaa778b395b5127f862ee22c88720874216be62056b96095f5134172c22c182c43a21c9eebf13a26bf117fc1622305ec96,0x13040a]) (by decide+kernel)
def stopd7_100:=stops 40 [0x3716f70204b70abb85bc4b85bdcd452dee6a196f73504b7b9a7e5bdc3b72dee69e96e8ae12f71e16f7ae16f7029cb70a1b85b900c325f4ec7f2490812ed18c7f,0xcbf6351ff54c7fd511fcb0dd93e15e589d0e52c5f94f8fe97a58bd23b2c5e87f962ff53c7f2058204dbd4d1fc80559636f52c7f6851ff5247f3df8857ea38ff7,0x2990b52fc2d526]
set_option maxHeartbeats 0 in
theorem stopl7_100:stopL7 stopd7_100:=stopg7 (stoph 346 1995 [0xaf7c4c1ac60ce770410da7ba0c4a0ec12af9dc7dc0e1d2e146823df0cc1c9ef8bf68e40c0411ef8660e4f7c5640c42a2b12ad86e2a19890604a9e126e9d2dc10,0x46dc17b9082fcadd7b81837810809d8f7d01b5c36b9afe413410cf7f5f113e8101ae067be36e855b10cf7c774fa40866067be81c836d08067beee927c3a10d81,0x4b06f411d5180616df80fa1183184730b6ec8833d9cc18c16f96e798260de460e6aff3c6667afdb3101be63a4196c96e60be3cc2db364b7120449c109866203,0xc20c800ef07e3fb54c1fd9e30c1dde983da33077062ee796c10307220410962de81c46f25b91035c46c4d1ae12c3813ea31283f]) (by decide+kernel)
def stopd7_101:=stops 40 [0x6a51ff58c7fd611fd1ec7fd5f1ff5747f6371ff56c7fd591fd1246f2211bf55c7f3ad1fc2d45bcaf0b516f2ff5542d4bf0b53132bce442d4bf0b53bd2fca647f,0xef5bc7fd6d1fc38de15e4038cbb0e336d2fc44c38cafd6b1fd8447fd691fd83c7f1c378578e1eb396e4823b9208fe3864825b8e192097ed4e3f89ebc2bf5947f,0x101932]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_101:stopL7 stopd7_101:=stopg7 (stoph 380 3105 [0xe477d89bbcf11d0185eb6157db0ea1c1161f07b1841f10ba52e0bf535a78981fdd54f13161b07af812f3b17913c3d6c243f1f5225c6273a547e6c4f3e4151c4,0xe857b5afaa4659884d28f0cc103072088afebe81c366fe44087b51c722176707b98d4c14220884457c3e92e94f7607c427a1d8bb18589c1ede0f6b00b78d8226,0xeb85c33128f048a45e250ad46c8ffcea688079128eb890211fed38e7417c831f9072174e4366fe44080160b1583ded90b89d7121bfb113ce812cc4cb3132da05,0x444624081bc884edc8810cc0f8323dc884cd0dd4940c0b4023e4eb57f2afeb5176b0159927e557aea0097b28d3ccfcea69b01ce244b33d8390447e95f40f5c32,0x20d0e9662101e]) (by decide+kernel)
def stopd7_102:=stops 40 [0x2ff5fc7f63b1ff5f47fd7b1ff5e47fd771ff5d47f46d1fdd8c7f23b7632ff5cc7f7611fc3fdd84bf75f1fc3fdd7cbf0ff5af2fc56de11fae23fa198fe326f0af,0x38fec023f9023127c809c93e20fa09f7651fdd9441cbf6891ff6147f3291ff66c197fb03b0bf3a31fce8f617fb11fcbf397d85fec1e72fc9dc7f277d85fec47d,0x6c]
set_option maxHeartbeats 0 in
theorem stopl7_102:stopL7 stopd7_102:=stopg7 (stoph 309 992 [0x8adc842de908383e4408110e9b37f22041304856c03ab615f9b1d89e70c32c3925e84afcc31ca3cebd51f4aaff3a0353e89d7040c5916434111fafa0710936d,0xc8af0c37d6d092fbb38fa3b2186d84c35c4be6e72a2ede8c30d312f7a330d308ba5f8667b07208825e77a0700c16475020721b37f2204b33d8619e11cc4810f6,0x44c10cc4810bff6260afb63a1773a3012847130bbd2613072e93e3ea61ce2e26872087424c0e1f4b024c06b671f525ff0bb9b9ca9871a3097ec61c653fcd89e7,0x641f530fb043311d2d442113158614c2c6e0f976447be2230cc4813df11d02de71b0]) (by decide+kernel)
def stopd7_103:=stops 40 [0x97664bfd971fc397654bf6bd0e52fc21dc13a10ee09f1ce09e1ce09fd931ff6447f63f1ff63c7fd8d1ff62c7f63d1fc52f624b72d51dcb547f14b2d52dda2c7f,0xfef0224ab23d78578d4bc2bf6947f44b1fc87c7e21f1ff68c7f6171ff6847f3091fc434254af10dd9f2fc434c3cbf6151fc437674bf46f1ff66c7f0e50f52bc3,0x6d38]
set_option maxHeartbeats 0 in
theorem stopl7_103:stopL7 stopd7_103:=stopg7 (stoph 333 2939 [0x808662639884cd04140bd07a6b91066213030f316617f6f904b64608f657d038251f5c30ef230eb09efa18f17baaee0e4cac888c4810b70cc5ee09366fe440e4,0x78d1bc96e440d711ec330d0d86821ec4cd1c9e86f88dce26cbc45670e2f4d40b048e624c42c18838c40c61fe30fb3a979eaf4545ddc2c7e0f9f01618c3dc220e,0x334ad7128f2cc1b41c8e9b13779e23a02d1542dcde835783a0ba0fa307c310f1a0970dcd6a621e0d5e9ef2091c336a9a7a3f9b9e083ec04b76e08b38a99cd43e,0x2d17b01051c720bbd8592c1f5e02c70e1b8311f0270c46c02c8e0fab0271cc164307d3909d7e8146622ec91899889ab8170e06b711d7]) (by decide+kernel)
def stopd7_104:=stops 40 [0x905f0608e2f8705f97c39d15e39d17e54638bf1c1a6578958e2fc7482fc3047f0c11c5f8e0bf2ff6cc7fdb11ff6bc7f6471fd9147fdad1ff6ac7f6191ff6a47f,0xbb6e10e5e843c82f4bd421cbd08764d2f4bd47fdb50af2f42bd92cb92d70af2e42bd924bd2430af2f4b5c7b2431fc73a2b873a2f8a8c717c3834cae12b1c5f0e,0x10fb765eedc84397]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_104:stopL7 stopd7_104:=stopg7 (stoph 584 2123 [0x8dff36543edc020e312b678c312316ff8a32c5096269f569502db5a624e8cc48c18bb9e398982817b5c2697205181349b221cc47be59822b710a4d0e1b372204,0xabd35d43eecaf313f3bfbfed313b1899a30b80c51a628531355ab3a816f8bf31376731330860787a3f3736263b144741353b381fe4312f2bd3be519e284f1351,0xa789c669ad6350fc301738df7a785c4c4dc6256f4c51def3143279a2713032143279a27132e07146db24d55acaa1f7e02e300ab8313b673127644f28d7142b89,0xff317318b78c58c62be30fb22e1747e025628cb062d6316718a78c52c62c6315f0662b69ffaf89c8fc31573a62a65bfcc53d9e629630f77bc4b82c84251be0f8,0x3e2ff5f1381e26319b678ea0fcc5bd1f98a58c3fc020e16be18cb8c64c9d5e631e10ab2318b0eebd170d8c5bd9e519e010718c38c60c62fe317b18bb83f31736,0xf18e59398e38dfe3a31f98a78a35c023631c318df8c69c6346317318a78c5cc1f988182e2305c3e28d3231bb18db8c6cc635e31ab6798d38c68c62de314b0663,0x1eb27863ce31e327105c5e3448c6dc63060f210a3b218ef8c76c9c4f031d7231d305c56344e635e317b17138a36c637e31ab18bb8c59c2798838012b008d831c,0xe009ba3446220521285f04d7ef46ffbb197fec4c43aef3c1450b626bb7a4d6e0e009ba3310b009719841451be111098e18c6ec6366318718bf8c5ac63def7a3,0x985f76118fb9009b8f409b4d9234462204409433826cf7a37fdd8e309b2c80e0a010700863e6f410af07042e91809b8bfd7cf55e23baf33c1450c626c77a4d86,0x1cc2fbf3e627ce8d820c7fc9d1bff21371901c8ecf10307d81e2ecfc8a7f8853e42e3747e1b936f840fcd8098fdb3821660ff20971ba3f36089825]) (by decide+kernel)
def stopd7_105:=stops 40 [0xf1ff7347f30d1ff72c7f61f1ff7247f61d1fdd9c7f23d7672fdab47fdc71fdaac7f64f1fd7e47fdc51392ff70c4e4bfdc11fcebc7fdbf1ff6f47f44d1bc4946f,0x6211ff7547f4711fc47774cb72cd1dcb347f11d2cd2dc474b34bf68d1fc36db8cbf4651fc36d194bf0db3632fce947f0db3a52fca4c36cbf0db44f2ff7447fdc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_105:stopL7 stopd7_105:=stopg7 (stoph 383 1011 [0x10779949f1080fcf6a38e44268343aeed97e50d626fb7a4dee0e8de4b7220411b134722179324d4d08e57bcc81c9cc80c5c764f767bc427a1d8bc7859cd5f3b5,0x72087423904c83c81085bc6866240825bb704216b7a075912750204f6227311f06cdfc88104c331188db20fb13ce19058727b439e3a084e0ef40e911f9b13c88,0x8b3bb39b8fafa5fec44f3a0425e6436113ff1e71de2642e10c84c1bf9fd321347d28fff695111881035c1b410cc4810bf375c57a1d76697e4eee3d6bec7f50e8,0x2ddb839110bd910bb8399e3128fae190f909efa18f121733b839128c4081c82237efa8f0447a0b94c6cdfc8811ccb63bd16c1098087425b1f6307ffd321b466f,0x85fd5c32231662409ec1]) (by decide+kernel)
def stopd7_106:=stops 4 [0xddb1ff7647f59d1ff75c7f]
set_option maxHeartbeats 0 in
theorem stopl7_106:stopL7 stopd7_106:=stopg7 (stoph 16 774 [0x572bf40a304e455c]) (by decide+kernel)
def stop_d_7:=((((((stopd7_0++(stopd7_1++stopd7_2))++(stopd7_3++(stopd7_4++stopd7_5)))++((stopd7_6++(stopd7_7++stopd7_8))++((stopd7_9++stopd7_10)++(stopd7_11++stopd7_12))))++(((stopd7_13++(stopd7_14++stopd7_15))++(stopd7_16++(stopd7_17++stopd7_18)))++((stopd7_19++(stopd7_20++stopd7_21))++((stopd7_22++stopd7_23)++(stopd7_24++stopd7_25)))))++((((stopd7_26++(stopd7_27++stopd7_28))++(stopd7_29++(stopd7_30++stopd7_31)))++((stopd7_32++(stopd7_33++stopd7_34))++((stopd7_35++stopd7_36)++(stopd7_37++stopd7_38))))++(((stopd7_39++(stopd7_40++stopd7_41))++((stopd7_42++stopd7_43)++(stopd7_44++stopd7_45)))++((stopd7_46++(stopd7_47++stopd7_48))++((stopd7_49++stopd7_50)++(stopd7_51++stopd7_52))))))++(((((stopd7_53++(stopd7_54++stopd7_55))++(stopd7_56++(stopd7_57++stopd7_58)))++((stopd7_59++(stopd7_60++stopd7_61))++((stopd7_62++stopd7_63)++(stopd7_64++stopd7_65))))++(((stopd7_66++(stopd7_67++stopd7_68))++((stopd7_69++stopd7_70)++(stopd7_71++stopd7_72)))++((stopd7_73++(stopd7_74++stopd7_75))++((stopd7_76++stopd7_77)++(stopd7_78++stopd7_79)))))++((((stopd7_80++(stopd7_81++stopd7_82))++(stopd7_83++(stopd7_84++stopd7_85)))++((stopd7_86++(stopd7_87++stopd7_88))++((stopd7_89++stopd7_90)++(stopd7_91++stopd7_92))))++(((stopd7_93++(stopd7_94++stopd7_95))++((stopd7_96++stopd7_97)++(stopd7_98++stopd7_99)))++((stopd7_100++(stopd7_101++stopd7_102))++((stopd7_103++stopd7_104)++(stopd7_105++stopd7_106)))))))
theorem stop_l_7:stopL7 stop_d_7:=(LA (LA (LA (LA (LA (LA stopl7_0 (LA stopl7_1 stopl7_2)) (LA stopl7_3 (LA stopl7_4 stopl7_5))) (LA (LA stopl7_6 (LA stopl7_7 stopl7_8)) (LA (LA stopl7_9 stopl7_10) (LA stopl7_11 stopl7_12)))) (LA (LA (LA stopl7_13 (LA stopl7_14 stopl7_15)) (LA stopl7_16 (LA stopl7_17 stopl7_18))) (LA (LA stopl7_19 (LA stopl7_20 stopl7_21)) (LA (LA stopl7_22 stopl7_23) (LA stopl7_24 stopl7_25))))) (LA (LA (LA (LA stopl7_26 (LA stopl7_27 stopl7_28)) (LA stopl7_29 (LA stopl7_30 stopl7_31))) (LA (LA stopl7_32 (LA stopl7_33 stopl7_34)) (LA (LA stopl7_35 stopl7_36) (LA stopl7_37 stopl7_38)))) (LA (LA (LA stopl7_39 (LA stopl7_40 stopl7_41)) (LA (LA stopl7_42 stopl7_43) (LA stopl7_44 stopl7_45))) (LA (LA stopl7_46 (LA stopl7_47 stopl7_48)) (LA (LA stopl7_49 stopl7_50) (LA stopl7_51 stopl7_52)))))) (LA (LA (LA (LA (LA stopl7_53 (LA stopl7_54 stopl7_55)) (LA stopl7_56 (LA stopl7_57 stopl7_58))) (LA (LA stopl7_59 (LA stopl7_60 stopl7_61)) (LA (LA stopl7_62 stopl7_63) (LA stopl7_64 stopl7_65)))) (LA (LA (LA stopl7_66 (LA stopl7_67 stopl7_68)) (LA (LA stopl7_69 stopl7_70) (LA stopl7_71 stopl7_72))) (LA (LA stopl7_73 (LA stopl7_74 stopl7_75)) (LA (LA stopl7_76 stopl7_77) (LA stopl7_78 stopl7_79))))) (LA (LA (LA (LA stopl7_80 (LA stopl7_81 stopl7_82)) (LA stopl7_83 (LA stopl7_84 stopl7_85))) (LA (LA stopl7_86 (LA stopl7_87 stopl7_88)) (LA (LA stopl7_89 stopl7_90) (LA stopl7_91 stopl7_92)))) (LA (LA (LA stopl7_93 (LA stopl7_94 stopl7_95)) (LA (LA stopl7_96 stopl7_97) (LA stopl7_98 stopl7_99))) (LA (LA stopl7_100 (LA stopl7_101 stopl7_102)) (LA (LA stopl7_103 stopl7_104) (LA stopl7_105 stopl7_106)))))))
def stop_x_7:=toC256 stop_d_7
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_7:4244=stop_d_7.length:=by decide+kernel
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 105 105 4244 0x7fffffff 0x80000000 (ofL [0x80000001,0x200000004,0x800000010,0x2000000040,0x8000000100,0x20000000400,0x80000001000,0x200000004000,0x800000010000,0x2000000040000,0x8000000100000,0x20000000400000,0x80000001000000,0x200000004000000,0x800000010000000,0x40000000,0x100000002]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nl:=4244) (nx:=stop_x_7) hs stop_cfg stop_l_7 stop_n_7 rfl h
def stopd8_0:=stops 40 [0xf855c02fe2402fe005397f03b17f2a017e14300bf8058bf097805fc00a92fda402fe0182fc32e017f02d17e72017e0a017c6e637f01bf80fe1e63fb578fe487f,0x8917f003d4bf8013a5f8afc02fc216017f03417f00244bf4500bf0d5805fc01312fe03c2fc48e017f7a017f01c17f03c17e42017e19300bf81b8bf801025]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 1130 108 [0x575d66ffaed00f5c698e92275218b226ee814922752ed087adff191c505e3e27915f58be608bb74332323e411b51b9fe6f91f87491c0c9fe089a48fc763a478c,0x29b7124f6903a491ce15395a16b8c48246313b23a6baebaebac4d75d67169d75c698e3a0758a45dd5f5889053a47d29a4afc774a74ec494c2d55f978d31d2272,0x4a3996a455a37c88d8a476266d738b448a9ca86514d9a29ae23609396d487c8904c543e2ebc0dc7d5bdfe904fa263e277f89b69392346d27684252e3928904da,0x46252e2722dfe023a47e44d50a4d89f854469141e45c534111a721b48664690192abeb4af0a4728688ffa26d89dfe93d51fdfe5b5d8a922085454e44282104e,0xb04452a650282234d70dcb5062264514edd146c82a9a11b50e21d1118db41ba332a37f8368a6e6c82ac7f7f91c135c206a1b13e898f96c37dff19029629a2a0c,0x82f6e934a8b0557a8f9bebfcd9195146ffb472257fc7eb890dd1055748f898224d89222a691a41247049e6263e1ea4fba2c88113447fd3528d90758fab7bfd7,0x1a88f0a8b45d7823a93f8fab7bfc8d24704d73d51fdfe5b4828cb92f2466e1b489ca248ca8837e44382972b1404749fe9f81b8fab7bfd1b04392a72b94164772,0x842131096a86d24370f5062722231098884bfa69a226c94a847c8d2036c357ca650446923e1c63e90dc0c753b11d94b964baf49d51ff55bdfe27e21d111a4289,0xa4d55234289dff903c888054e8dfe21748fddfc883748a40300a68079111a4ea0134357c2c1456a66223824d8f824099406d86af82260a765c146c97a8813e88,0x51111a726a2a23e8b650a065bc57c72e02a116bdd151ff77f8290aba8250201450d415f8c515af750ef9a090e221018824f52a3e6cb690decb492f230445272,0x48a332323e41044c53b74341488421340a33855d4cc54712abd09be7ffd56f7f91891c893ff1fae1535490dd248e7a9111a29aa084c442efa680f168b7bfeb0c,0x1b3d0df23f038a8e39b139c4fa07]) (by decide+kernel)
def stopd8_1:=stops 40 [0x85f82b45f82e85f9c045f820e92fc1202fc2c4117e08415e08417e08264be0008ae0008be0008af0008bf0418be0418bff408bf0530be05c8bf5808bf0448be,0x43da5f8968fe084b4bf1451fc514117e0863cbf0458bf042665f84b822fc1562fc105497e0a717ed0117e0835cbf0460bd0460bf0550bf0cb045f82085e82]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 1472 246 [0xda83e7a00cd96a4cf4ccac3aaeb238e24742f2a6beb1dd6291365fdb89cf488742b02ffda44e7a4113e17c822564421d1dd75d609b4536e249ed20749157191c,0xbac4da67a82b6281e3a4acbf4fbaf3a82a4487b16284b692b14c79e17e7b499d39e6e0bf5f0d57a414d6927bebd24bd2469135905867a72a72c714a419e8da44,0xe848af770bbbaf2571a65e934f69128b6714b7d653d8e91392baeb109ac34d6273ebaebaebaeb1575d7691eb121e959f92b230e0bc31dd5e83d2244d7afaeda6,0x35d7913edbc7aebaeb49aeb37593de3bcd8925a69ac4a795958ec1aebaeb2b285945c45e45fe522aa45563817f59b26973ebaebe05acdc57dde288d091494c65,0xe27227d55d6471caebaebaebaebaebaebaeb76c4a40acca9aebaebaebaeb445aebaebaeb8e955d6a3827816bad2524495d65a95ec5468ac4d63bacb412722631,0xcfc52255e56563b1575a362a8cd519ac7f75dba414b1579f8b27eb1cad095e4578851a13750d0ad723fb139f6e91098ab1cb8f9c424a0536e16a44d83bce92da,0x52a6bc0f923126c497f6e273d2692fa07125bc0c4491d25f4852d43b6a7b139e1ba4b781888eb43988bf5910810de27c8923a09ac9ea965539aaab49ac56457c,0xedaa07547ea1cb608cd63c89111afac76093b143aaa7b139e0823b923a41d13f6e6bc104ea5f40ed991a4ac4e7d624f6235e2564421d1da4da5ce70552470747,0xac0af8b48a4554b0a999534fda9fd5452a985539aa835532a2128e38d76e0bc3057a4507a97aaf5f589344a139f6596296c4a125f9ed224debad2d2f92fa5dd4,0x7d3eaa95d542ae7873bf46cbf139eb1575a8e265552ab18857b1546a2044a47ca302e79615ce92381c4891224aebaeb129226b0ebac4e7a6baebafcb4d75d6a0,0x254ffa9a98552db562eb0b557bc2de96da10f1572b239ed078891439e3a2db0b9aa03b11575ea7b2312b751648e9139f6e0bf5f3d57a497a3df5e277e3b0a5bd,0x890cf1a499e9ad1b591084c762bc56e1a923874542d108915e07447ec4e7dba4e6aa46aa1cce47036ab1a25510679bed36ead8a00fd89cf1284df1290d52eea7,0x82fc37fb03486e8952470c9ae7512a02071d25fc91fb139e24535862d7d03a12225645788528a1dd50b4f6273c1044f24748bdbb130477b704476d524550f59,0x56b9d51afb284be935e25da449b125f89cf1d8e5342b6ea6541225bc480d215ca19f514ba9eeb139e0818b24749ec1038e92f821995f40e9991825067a521ca1,0x7222389afaba0b27bd63b64a715457aa217e1bb733d39105f396f0de2531d81f58884f734152ea27ab9d28a97175afb8ea4aeb139f587b3dc488e9164c2b4f53,0x446bd2658ecb85396a2c353d89cf1d6caa4154101740884f73717f95d452d6dd2fa9717cafb8d5d437109a]) (by decide+kernel)
def stopd8_2:=stops 40 [0x5f82ec5fca045f850822fc10c397e087c4bf1ef045f820d92fc10b097e41a3f8220d2fc5647f159045f8218d2fc39c7f041ce5f820c52fc6bc117ed87f04d8bf,0xe97e2be08bf085045f82d05f820912fd1022fc354117e084c4bf04f0bf123045fde045f82705f82f05f90045f864822fc16e2fc104097e15608bf8808bf0414e,0x20f52fc104]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 1562 291 [0x58782c2cee160e0b035b02bfd9e15de0ae3055382a7c17fec2bec15eeb70adb05798df3c284c223a14bc277d6d042b81d6d68317815ac09f622c14698e08071,0xb226090b0324165e13a165676150e0a6b5a2140e09db0477822fc2111c3a089f04438216c0c663413fc45952a1291825470e164e10b23058fadc2c6c162e0b13,0x51c05130259b3c42bda02c0aff24a5812fe40ebece13ae33c0b6f016d602d9c05b180b5f05ad82d5c16a60b4f05a582d1c168602cfd9e1676482cdc2742ccc18,0xb9367db82fd7c2e3c17165785c38147bebc285c088217c0ff60763034d818dc0ade050367ac2c7eb0becbdf9b2fc0b83670b7f05bd810b7705b982c9c04efa30,0x650431818ec69ba37885d9815bc42ebc6c31644ddc0b730581adac8e805d582e9c17460b9f02170ecf02c0c901306b60ece40702e6c172ef6164e004a7050180,0xd8985dfb385c580171c1a145601a8c16890177e15e160e3d81776cfb7130987034f8172c0ae6e2c37c8e00d6605d3676fd067af6176eb714b3cb3027ec1c0933,0xd686fb33c2bed6eec8f3c75e96f0de9fb4eee1e2bc2fac17ce0be324eea63b02e080bdf26144eb4426c0bdb040d93340bd705e9905e78cf0bcb05e382f0d6e6d,0x98b0355805771ec0bfb678984058290c7b4e21989085fb80b820292c9da0dbfb4e040f9356e5cd33fa1805f9b221d111c0204c98217de130b8f084403538173,0xc1b1b8608609856441626088304c98299c03bbb382bf80305c6e01826030b0f09f0aa37b0303d9e060584301c1806104c7807737b057b20bff05f79645785858,0x185e1d8133eb603c1ad0388307c240616360266c0efe0161c7b0c2b061380c236780445829dc22fcdc307c211058b87497c265c03bdbd82c19330bf48347bcf0,0x18ae0c5321d76189e25e189623023cc1186410ce07ff03c381adc0c8e0c47062188e2cf5658fd597d14eaa99e061f8d818762fc30dc3a076e09af02cec8030cc,0x912fd7ba15b6b611a02863f811d0302cfc0134640f16b733cdcd97f6f9e18f600c770831cc18de23863580bf3d86338318c062fb3861bb3cdc775f0ba0c5b02,0xd75b6e6864f8101936cf5ec2fdcb220b43200c9706498109a7035db382c588e191ec99e6e3a18ee0af43aed043581e3d68325803db0bff619160c875be786419,0x8e06638330d9c0cbf065dadc7435ea9314ec15f90d01b0c168865b8d819662fedc0caf67865580329d90d97e0645b3c328c3a93eb2263b15f904979f280d7e05,0x5c0b2ec2ca950955167faa2f92a7e080cd76788207ec02d2c2c8e8826bc0f46b705930215e168e1009ab03638176c0b1ed2c37c5ffec0cd367db866780332c0a,0xcfb2b7cf0cf70679836019760ca306778419d60339c6f0dcbf0b8176ed785a790e9b7619c61066f9466e8286c136636066d8411462fc21bc100607a70367819,0x5e1a2e0d1301f388687837031df609af0b570e8ec26ec03d78059f1ec0d0b6785f88408eac85f86f35e05a99d8e84db81eac8166c8bfb70341d9e1a0600cff64,0x861a7e0434ec834dc2105dd86998978697946686958349c47cf97841181b5c0bceb43d34cf0348cbd817c615e05ad840347c1a361ddb8137eb60da60178c2472,0x17fe4c42f0c0af41776149e0a2f20827036d805eb070f6d85f9bcfb70c8b06a78dc352c84897abd30afb083180a4604bf20d47475e85f86c348c670d4309b8af,0xd737b110b6b20bc0c756bed80f86b40e84267816be4204e1900dbe05ef5a1beccfb70d6f006b5810d6706b19470357c1ab6ce06ab8354c67e70cbf064f857c34,0x89786c58361c5fa0c305c275785b1b3c2c7c3baf0d8312f0d7f1185458bf09c70126e41af60d7711c410e6080703e381b9c0cd6cf5258fd497c15df33c2fc370,0xe5f88eeaf4185c980b6720b230eebc27fc1396093b2087703e5ad066f007b79036bdec41b5600da720d28f217e1b46106cf8366c1b2e3d86786c98370d0f06c7,0x80ddf6786ed8375c20818806e98373d9105b5adc109cf0375b391c372c0b464086798b781fb11d35e201f3c84bde7821b8e0dc3006df810dbb06db88e1b66419,0x44d017e1bd0af0b6f0804e981bcc0bf605a75961be1fff606fdb3edc37dc01be60547037bc1bd6cf5c2fc379d904378c2bc11d1d8217e0377817dd6fb34106a9,0x1aaef62c8af04753b3406f705a7b0380d9e086ff8420]) (by decide+kernel)
def stopd8_3:=stops 40 [0x2fda0a2fc35c517e60517e2aa17e19628bf0828bfb428bf15d0bf3828bf0e9145f80145700145f06145f12145f0ff8dfa86fd43f941dca0fe5723ba548fe087f,0x5382fc5782fc80a2fc324517e2b717e28204bf0ab145fc4145f8a0a72fc5762fe50a2fc284517e58517e284ccbf097145fd6145f8548a2fc54e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 1383 274 [0xb889e45787078456e7ba0e0b0565810e073a471080348d9fecbfb7030dd9e6eb220336b2260e704972cf00b7305939647413cc095b6409df0807ef03f592471c,0x26f41cae0e530ade1c9e0e4b062c89888e9072384e87219d871f838ed6871b838cc1c5e0e2b07138388c092e00bab078c8e39030e1f070d841c2e0e13203e3a0,0x860ebf075d83adc1d660eaf071983aac1c568e1d4e03a8c1d3e03a6c074b80e93074783a2c1d0e0e83073f839ec1cee0e730737839ac1cce0398c1cbe0fc396c,0x9d83cdc1e660f2f079583c9c1e460f1f078d83c5c1e260f0f078583c1c1e060eff077d83bdc1de60eef077583b9c1dc60edf076d83b5c1da60ecf076583b1c1d,0x60f8b07c383e0c1efe0f7b07bb83dcc1ede8e3a061ed60f6727ec5dd5e1ec60f5f07ad92774761eae10f5301701417be1d87a7930f4b5b6f1c3d1c1e860f3f07,0x38e07fb83fcc1fde41fd60771c3f9c1fc60fdf07ed83f5c1fa60fcf07e583f1c1f860fbf07dd83edc1f660faf07d583e9c1f460f9f07cd83e5c1f260f8f261e9,0x9603f10470821ad040fc2076103708198102f08158409c2046101f080d8d23880b8404c01e3b61a0f4058807a3882016b7d8803adc0e200641ffe0ffb573516,0x842ac214e10a3084f9084dbd884b810930211e108b08438420c020fe05923107b083b841cc20deb6dc41ac9d80fd68e20ce0418d90417c20b6105708298413c2,0x88b8444c221e110b08838440c21fe10fb087b843cc21de10eb08738438c21be10db086b8434c219e10cb086381fbd1c430c842fc217610b70859947010af080f,0x1a3556c3f10cb2038a2eaa021edeb703acc1c0236c08b38458c22be115b08ab8454c229e114b08a38450c227e113b089b844cc225e112b08938448c223e111b0,0x3aec1c0e176bc3323b703f04229c023161187670460c1f822feb608bd92045dc6e219e1103308b988e6c410f73670eb7071180e1308b22c8ec74045bc6c116b,0x332341887f583dfc6871580f10705809df4613ce10464c086b810371ed5b0fcdc8e231e36083ded9c3afc1c4eae070384470acb0e64621a64073749f74761eee,0x1bf1a088dd811b70047dbbf8c52101f9b886fb388d988e0736083e0d9c2ead9048e071783d7046bd6e08d58411a71b0468c68d50233e37119b08cb810db081d8,0x6dfe410e708d372388e58d87f783e2d9c38dd6c0256c092ec81e470471c1fdb9b188bb810e37a081f803a0c5e2bc0f877a07198382d7fb877e8d9a350470d9c1,0x1d8987658d0387cafb7bcc51a0a1f67423b611d72b70423a62388398362c8b23b130ec71a070db20ab61fdb8837901f208e786ffd820f4b01d860e0dbe40a3f4,0x1dae0e3b572356c3f047bc6e23d611e7087d9080ff307c9bd81da60e83127429cc8478c8107b05a7b56c3f12388ef8d8203d3c01d9eb722130bdf066083bb27b,0x1f91c47dc20821fee0f9f670edf071fb20792de470440c8142be1f36f6076d838297dd4cc8c414a65ec3f2da346a6e23e623821fe110430b20e4378e441f2ece,0x9060207d38b82436ae072f83f042e99e6bd50890b8d82426346a09078482c0885837418087d18d0e5b5bc888e240eae09018046ac0883810471ec11ff5b047ec,0x3f51cbc43a2238a1113203f3741ba087d5840e6307e2bcdd1b346b6e1f8091788e02456ae1a353d8244e341223672d86ea3119308bd8443c20fe0487c01f8801,0xdc421c5a93e0b22c884c3c7c22dcd123b00ab61f821064209623891b87d820f53670f1b0735b22238919ab86e222e03a0c441f5e0e671af4edd0c3723668d4d0,0x478104f00a00f570793839bc2bd0bffdab61fdb824be05fe024b6cf5c12570084583746255d1d8987918d78209298d8249e346a689258491c47012431e6091fa,0xf96c499c0a1257091fb2466e8d88978425c20ae1007024c6346a20df9101f7e2e1e5e0e776411d0bf4fc055b0fc44ac8414c6c107ddadc3cac1ce6c8b23b9108,0x8226e0417c6c0c7410fc77b0f37073f80d3b74f6ad87e27e21d111d21133020b610d1a821f86b70f33073d8d78ec7509fdbab61f8939849bc470126b570d56e1,0x849dc1b]) (by decide+kernel)
def stopd8_4:=stops 40 [0xc654917fbba48bf0d11fdb14917e9563f9238fe48e48bf141ea5f8a09d2fc57c517e10a28bf15a0bf141225fa2145f86a8a2fc509897e29e17e24628bfbc28bf,0x917e10917a4ad17e70917e80917e16248bf1048af1048bf0048af0048bf0c48bff448bfe448bf5848bf2f9245fef0922ff77c917e26e3f96e8fe5ba48bf1951f,0x32c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 1316 1182 [0x40ea2bd3b2eaed51b01071a5ba5472f276a471084262008383690dc8d247f652d4189c888e213402a084b99e6890adebf25447480fb0464543faa39111d22b71,0xae0083b2085a553882543f042e99eefe441ba4ac54202f2d2a6a095b7903c888e93a83f9727b0346a82d457ab72ccca49a4704e70fc125cab4bf4a0741abe213,0xf6bec436a1f82d7babd87e0a4124704a03700b74a074815f2eea85d40d6bdd0bf1df341248c4420310486a4f65b486e40a925e923565500a92b97f940fca8a89,0xfff6ad87f6f5893fe4704e701071661195014e4447101133a6a2085df6680922a2d87f5915510524ed4721b95111d2073550ca8add08d942f9501f8e63ff8af2,0x7c4a69d82beb17cc1439237524df49713eea11a892e827d126f91f81c52f999446047d4363b133b6a0629dba1a0a442109a111f50a4a80a038ea76d514a8af41,0x8036e7cc01b311891392baeb23f15759b5db0deade221301b3276225dea2b18892466cdf41e3f6cc8c43a20450e6217524df4fa83fb9b82213482ef7f58c4173,0xea1b0cc1048edfaea25208fd1b4897756e3f6cc8cdd6474d862c89bba51ac8e9bbb040f23f233759b5db376bf2d7b6a83e75238086ed001b72e628c43e5ae456,0x73fc406999186608a8c1b44c4a104d20891a014a7129aafcb9a218853904763b86a98e81a61b17757d693ba98ec372e1b4ed30cc8ed11b9b4f6d414a669c75fa,0x8e079e4d626e7f9be83c7e4690500a78dfc880a2d2888e3eae4373fd1bfea0f1fa6b23126f8227c2f9043a559164763a1b48c61bfea0f1fb664793d46fc7e073,0x563fa91211c49b133fc37491a48fd062fb4c94135ecca7c958fe8d7207918727f86cf437d21ba497c7f1d7122029603c703cf20d7c3460ba8b2465ca4be3f3dc,0xe904a3691216a725627227d3752c0f4d1c140fbe5eef4e44c148ca849e9897d1b95e947660d58e07a609fe090da4121ba48c12474ef1164591644c776884b981,0x140abeb3f4c4a84af4fca2452cb2888e07ae10a4a3fa51be6d35a07f9789becf2c0df33c7373fd078fd4684cbcf50affb48507f50525e8579aa3e7c91c2b511b,0xa62b02a37fd41e3f0dd2469032dedca2be29851d25f03c96f2345993fd2469164590de213e452ca3a0ab49aeb89c891fc524a9281eba39b4d66f891223f932c7,0x33cc02df0712244892baebac4c7e9006dc9cbb2c915314d5a56a56e5765b6081888f59563124f31461b37d078fc0aec09f449be263f121c53199181698acb2fd,0x3cc4036e2]) (by decide+kernel)
def stopd8_5:=stops 40 [0x3245fde245f92705f92f05f90245f864922fc96e2fc904097e15648bf8848bf2414e5f92ec5fca245f850922fc9162fc25c917e482a4bf6848bf2460bd2460bf,0x1e5f907982fc210797e7322fa578be406379008ded963fb648fe58a3f920f52fc904e97e2be48bf085245f92d05f920912fd1122fc354917e484c4bf24f0bf12,0xac4]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 1041 182 [0x3996817183629f614f70660817784c776829e6480508a77814eb06e47e1b14631a282610888483b48fc48256c07c636691e48e29ce14e3088c3300f8c39836a4,0x4bf2471f82666744bfcbd973c0fac84544c6c150f4ff014ab572d1118a85b21b150756646837fd0540c1c14ff47e05e63d46fc7e07373feb805ee6cc8c4288c4,0x880a57a3f1d10c8fc44c6c6e6e7f9bf1f80a9788c054ad5c9fe1b0549de82a4637c0e1b8a8f897e48c529c292614670a0f8546d1f880180fadeca1af85c4545c,0x550c7982a7eae1be1a93e0b22616886ffb6e2a7646e7f9be83c7e296604f609d393ae09a984462a6eae1b8a358b68349dba186e46e7fda47e4bc54cc21d048c3,0x5d8d9bf5c135b0b23b9053ac296e113ff645fe3bec13832bc4d5c6faffce6e7fa0f1fa408556c460aab91be02aa60cc1130df04154f1b0552d3fed238aa388c0,0x40554c2a7e156b081466e0a77852fc6c559c2ac62380a478146f0a1384f3c277e100701f793f155f020a33786f3fc2e270e135f21d3693f2fc0fbc0283c7e0a,0xabe09c981118abd837c3e737c55dc1b8a6380c742e09af13670e8237fd41e3f27f887444794298653fd1af04d8c23aa7f9be83c7e4602ae6ae7a8df8fc0e2ade,0xda0d5f044ed4ecb869191b9fe1be2b2e25e2b26108113f449fe1b158f06e2b1623158712f143706a0c1583644476884b99fe828dcff014cb06fda4bc55fc5b41,0x856100b01f99df15ab12f05186275e9ffaf89c8fc753bf9e07e6041b8ad3856879048c7410a67837c3506af86f99c73328568c169182b3e51f8acd854ec28762,0x988c0573c090a6b851dc5b53fd2d7ba17e168215cb0804571c468353fc570c7a2b7e46f9b038add83715770adb8979188541c8534d1fee28ad9856bc47051cc2,0x5ef0af588e4bc50fc1a2bce111a9fe5a2177df6022b364078fc578c2bbe0536c0888c576d91026d637c100ab788fc0cb789d592bc474d78a37fd8fc115d700ae,0xb0b840b098583cec47b0160b02c0e16030223ae65a08aff842109a114f30a6f84501c19c67f827165789b784ffe7f5078fd0810afd88c15f7237c27f8af98371,0x5302c9e76a39bc2de0b25816473b238b21858fc2c7642c6e13b238b198162f02c560589cec8e2c4610b0b88c8e0b0f8123818842c3606376223e414897c0c500,0xcd6042196f163f0b1791180b338100b298592c2c76162b02c3e160b570585c2cc6c82cbeae0b2d83310b278591c2c6e16270b1180f402c0e16031180b2b80416,0xc82]) (by decide+kernel)
def stopd8_6:=stops 40 [0xe0bb20b0bb5858bf5958bf5938bf68b0bf5860bf5950bf0cb585fac085f87e8feb03f4bf2451fd612297eb1017eb0415e01615e01617eb0317fe9617e41e58bf,0x13c8de242378908fe4723fac1fce6c7f1511fd607a97eb3417e1aab0bf58f0bf123585f98d8feb0c6cbf1131fca0c7f59bc65f8eb8feb075cbf59]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 1169 1435 [0xd817863ba10f12bd28deb49ac13cc1fdc48ffc9af8e07ee4897529f0b91dd87bb6c5d8976b0d3a8be2204d7a474760a6bf748471020844b7e1640b5c4d7101a4,0x1acf8af61548868a06b5423bb4d62564f78ef1de44eb424f12575822389d217aeb3a2a0c4e4aae3b8e07fe0d789c89d644c115e9dd0e8837120925fd7792381f,0xc3741c4063a21348af8c421065baacb8f9c2fa076251040311c771ae6274417498dd42de06915f486c48e647425fdc42c8ec744a4fa40acfd24047c294905024,0xa0ac8af4a084eea820590eaa6b886b1ac730508d62428225ce88a98ab0adca6e8e8a8203846dd0c5913ce1582beb10811d16476475cc4e882e9446223e956a0c,0x7c425d0b4e474e141486e58aa37058453dc7691223a951cad0e8243327f8f05e19eabc43c4292b56fdcd79bf17cd5634897529f0bbb4a483a98cdc5d897525ca,0x482063b1d0b7819e8af8e86c8d3b2fee9048c763a332c228829f482608af1dc133a8eb8ed38245391d13101748935f58ec772269ae271248e0608ee5b495ee92,0x36916ddf288843b23d7103a2c8bdc3304410d1539448a54532ebc46ee91dd8ed2223a40b40f168c953144c8ae89b948852f48b910fa820993fae2720a765ebf7,0x6260be244891da3a9263b034106de80da089d16314d040e082eb66f2de3b1312c8d2e88e86624484060a2da6815710876b8804265468abca848c6b27ba705885,0x63b1d04368392ca9f1090391312af6b8842131cc2e09d04821ba5814bfb591c590b8be9bb92cb30ddd49ab52765753b134dc31d483fc1234a63b0bbb3cc74486,0x6874447ae2f75e71cc13743a066d644c59d2255e56811d95fbaeb1d23821b5e85c109a1d8e86617097c0c1ffe5a7c369f95ffe69722410ec744e448be912f820,0x5d825d14918265aec8f589bc528b7a481828b69a017eb88421dfbbb6d6c58243c623aa38e45904e145de4119976caba468147c86d5a8330dd07ac740f2213484,0x26b12ec8e56569259892ab4d35d63aee382079102fa40]) (by decide+kernel)
def stopd8_7:=stops 40 [0x80e45786e45f9e08fe65e3f88f8fe1ee1ea5f87be82fc3543dcbf0f7785f89187b97e583dcbfac1ee5f87bce2fda07b97e603dcbf0f7a85f86587b97e103dcbf,0x6930bf0d7985fcc305f84985fccb45fcce85f9c985f874cc2fe6202f88146fcc37e61fc30fe7a63f9648fe7a23f90e45df22c5fd6e45ff2305f84e45fa0e45f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 1036 1594 [0x14d48cab4a9ca0923824bcefc0a143c5111ad2821da47f96c4f7e4704fbd709144888f927f8f3dc49b053b43b935e8317a1644a69a281f3ca0a4aa8a223a48c4,0x4e2d5f2e5405f714959140c123a029171d8ee436716af85cbefba064523048ea16411d8982a3ce271d9b1c12265c6b01491cdcda72091c762668574226c92ca,0xe548e3a46aed4107d5c4261986c444c4ee4591064a0a0b5c43ff825570c941415640c43a091a081047ac4a198856d26086f58ab89111c42623d5e53720a765eb,0xaa2581e0726523a76d81f2591d6207042b5b748e84426304041222450746e28108c064be249af1d91c109d1e448a44be06562941e9457595881128d8976275fc,0x8c6b21ea9082eb8980ac712849b800a78108952744b7dbe2f95f89add880116495fa4dc7fa44e4408668eef3de91362c4fa2cc148eec486647042f56092b3764,0x87964ca31d5044327e98a3a9c82096f1095717227224400a7935c4888143688e91231514de4480a7874b31115392b2debb2f8b2d8c1d410dcd35531f24782485,0x5d0b83fcd7aac8d2e91c4a3611fda226d227d3723f0e923818e8226036623f1d8e91e3c8833edf69b741f3c1464431140a680497573a7a8ac8e8259958723805,0xaeb4eb4f4d758229a3880eb48489e929d04aac5248d29a6d0b8089e8e063681e900e910408968e6f4a2de9418b226ee88e909d488024bba2a878c44279048aaa,0xee8ed396b968248e092304bb8957a0f426dabfe3935e6c476232976054e41238ec742bae2124405ae223a44912844f711051c0d2935a489d91d226b2baeb2b2b,0x446416514d8bb8240125c036623807886e01d218917bb89d7d606022b8391d36d062f2254c5776a535eeca28850e223fd552312cc4e50cc7a5111c121ee06e93,0x40f4a37ae1b4e41238ec4ddeb89644244f0a083e448dfd70116c8b9561]) (by decide+kernel)
def stopd8_8:=stops 40 [0x97e1ab30bf98f0bfbd30bf98e0bf99e0bf2130bf0c9985fccdc5fcc0812fc2ae617f12617f3029cbf0a1985fcc2c5fcc1332fc25e617f5a617f302a4bf9938bf,0x7647d1d91fc5f47d17d1fdac47f2fd1ffd4e2fda7a2fc97c7f2a71ffd042dfd742ffd1c2ffd082bc07a2bc07a2fe607a97f30274bf15f985f842cc2fe6048]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 872 1746 [0x51cc409238250248ab89048e8de0d4a39890275f5888e90f95916d054bee888e903459908b5c4470486e068a6af6af829349d9714062f46bd21c49348e091377,0x248e094cc591084c569a39938b5c4474e44391d1440a0e998876da8e575c4248e0a19950a2239bd56cc156f050557dc9659446e6d2bddd20782c91c12075c70,0x50cc15cc41966402d710e881247048b207370da41816b808ce48246f07a5c8874c65cc54fc731f16b8b23a59808c6a65ae2321738ab5644aff0cc4279126b03d,0x5c49ff4293722c89111c4262b4daeb958a088e9ae2ae210420f4a021f331080c6b8843e2ac8840608484102083a66215b4980891d225628213aa51071419887e,0x9ac332382f0f9ef1de275a126894f1d8087d26d75aac072278239a3896c41050989e3b12091299868237b22130cc36903d7310619808d6b65ae2371738a03a13,0x621a243f200a5acb1229407a448ab03192c914d03ff1415c2a4375014b023d811dd923886e00a5810994386e2444620f748a410e824122091a4078bf25053ee2,0xd200fd8805a46f8b2e5340f37886a0906978831644f3a00b0f1647440092e0ba311c55c0f208981f910ec606bcb3053415daa811fc4704934628f7c3cb323c10,0x680f591d111eb81d62ad01f1f206219d3407881bbab206939d2812b0501f1eb828f4127d6cb3132e51111d4126d6cb31d2cc4884c46882102444c7624f30d017,0x1e44903f246923a1c89207e44903c831a]) (by decide+kernel)
def stopd8_9:=stops 40 [0x2d4bf1170c5f862832fc28c7f0a30c5f864b32fdf0fef8317e1839cbf0931fc24c317e18344bf1ad9c5fb41ad2ffa0d697e706b4bf3e31bcc846f3211ff7947f,0x10062fc2c4317e11a18be1018af1018bf0018af0018bf4c2fa60c4fa60c5f866db2fd50bea8313ea8317e19b64bf4b70c5f84a8fe18254bf1651fc594317e19]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 1296 1830 [0x25561d2092e1047626246112e70cc426937224f312221d89905f9619887685a02052304890486621d9169391d052f4bc82181eec8f9031303eb23e44c8e3a470,0x5d6358174e04971b49ce9b5070fc0f23888e4fa825380c5e07826bebaeb25e4756c3f05070094649baed0dd246174e72c387e244aeb1ac8d21ed890c4a77956a,0x235e92381f5d76d6a5919bfc2eac1d26da049375bb86f58702e9d2fb6243129dc13fc0a43a48c500af69b703f1140bb2f0c59130441961f91fa6a8ac8e8ef257,0x2c42cb2e4409ae242b476a358748e8a52722409aeb149bfc535c65626bf507dfe8455c8af7e095e031d1d894c8e6ff1d8e91c0f8d35d677e0a16409560c5f582,0x76088f5a0ba5564697449125d02a8a0f04aeaed2f504b700778032b12241774d708a1ebf7ac0403bc1f6d2435786bc054145c949744a7c2e007793a0960a52aa,0xac4821312d097b4d16440904d7135d635874898a6b0ddfbaf355051b01d2843eb10965b1f956528ea1f547bdb0e94fa1422447444243122eef5550ba8711129a,0x25fad9bd5bd25351d8e91a5314bba44dbac4824526909711090c4a7748921c4406223a48ba848894c8ed0cc417488878929a12e1d5d4d051f025dbd101a4424d,0xeb02cb63bfb8bd0a475494a82b62070c44a152fa7d09e5437748921c53313934bc836899a9293c45f11426b8917894ed10ff2fea45e929a43fcb9ef77505230,0xbe9ac486b00e9ac92d244bb890ef8319543ceadb052b026184df25a915a2c3655457743be909daa55e0bf8a4c54393d514d609038900f1026b124e41f1aa0a4e,0x8aa9286295581d2922bddcd7a40e9053586fe2a82979083c0b2d9e29f286bcaf8a213e11954595722048e62bb54887031055d7582ade242b54ea24edd1504c73,0x65cae13504cf3ff9beb06d2bad25560748a4d48e44c95651a83f65414cc0996c890d2d2b82c72bbca28fff60b64b68bc8bccbd4a4ad49ca96d50e5dd55bd4156,0x48aef48989e2238101598ea121526eaecb5a831d8d9adba8544f1040eb03f31520d6566854aef1b9445916459131da12f69a9aebaebaeb135d68aeb174a86ced,0xa84318eba9e55d8aa1c0a93473118282026b9115503d33161405e1bca405720ff0c6ae710981e6a44e4aebaeb1575d692e589e09a68e8e15292b4289f17df24b,0xf803d066f9e5c868556d95041a251ee2432dfb0a2691d2f735aa7d5452244895589151b504db22bc8844c952c28e8b14b3cb68a39f91c26aa85154ada86354ce,0x121a726162f4054e5052ffbe8f504e3474af77ee503cd7a40e91076f3794f85236a28765f346a6f6da8bd0807862207d52a40e246b8a3826]) (by decide+kernel)
def stopd8_10:=stops 40 [0x40c5f860a72fc284317e18b17e184ccbf0970c5fd60c5f860a92fc34e2fda062fc35c317e18c17e1aa16e10316e10317e1ad17e1ba17e70317e1d218bf4018be,0x38e5f881bdba47f6e71fcb2c7f0c1ea5f8609d2fc57c317e10a18bf0c1225f86a862fc33c2fef062fc3382fc3782fc8062fc324317e1b717e18204bf0ab0c5fc,8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 1194 1852 [0xc0ed18749c8744d1e4213f109db25a091cb6426e213310118b3084bc42560e109380848c423e0846c810845c3e9643dfe1ec328e8f743b3e1d6f0e8793903c3,0x42d6216710b1aff842be215b020fee41be208f06be5e42ae04f35bcc2a0a6e202703ff6747dcdec2e28854c429e214b0850e8d8851c4286b6ec1e873a3c3e077,0x5657210d18867c2433621971af3dc838c1b840564f890ba463a5635e8317da56548e4326218f10c580861c461c178610c1885fcee42f65790bb90790b98216f0,0x85eee10dbb5e436621af0181e02a18391f4bb610198307e5c2f7735e3ca60474cc1c0125c4723121ab01c824c197d414ec405e1fff08792c3c4644be321a701e,0x50f9754151c0a7e04eb0273821c704386b71c20030fe5807e6def8fbb87d3c0ef907a2c0f15a3c769c12661d2f0e8b83804998ecab1c0f1ae2120f21bf0610dd,0x3c441622071101887fc43f621f710f9887bc43d6b421ab10ad821e710f18877c43b6443ae21d310e78872c078908d8843c41fe20fb10738d209709ab564aa481,0x5d4d7910f8388752c47923824b841641215f021441d60826c8591a865b5efc152c09de4400e0c7e7c3ef6c9680f178427ec3a6e0e55d48e44360f22171109888,0xfc6c1fa72be446eae111984c7684b8ee5ad074fc8d0ccb412396c88bc4456203b16611138888c1d2100a9e0f6c80dc183f4617a0dc795c3b8e1d3b0a0c5eee5,0x17571112f80f0cc225b0112bad2253010918d0810dec1fab2bf5d3b2e463a8614062f46bc893c1c8e449634891c04486137705e0607911f888ec6bc211f1b908,0xc45162388827c0e5950553114388a0c44fe56cde3f9e040a3087ac2089edaf227711398083bc02472d9137889ac1ab7ab54bee811338898c1c3110cc2047641f,0xbf2ba82ab83b783ea6f63e361ed7023a24be342ee457603f2115b8408acc1157822ab1153831ae5a91bc73111c8a8c453e229b0114b8381e4526030390f788a3,0xb0f8f87c0c222d302459e22cb03b9e268ae410204f6440a0e9988421d122c71161811238ef7ad84096ae083cb6421d23821d0915f80e43ee21f310798828c4,0xc845fe22fb0917b88bcc39840b6042790797c045de22eb0bf691c8b9c69171808b7cee79840ae0591021d569a44a621fb01c8b6c40e61088b5d9554162c40a62,0x656cde3fa613f1ddb05db8751d32d4880c07230f09057812d9185b28a82c9830516dd230703bae266a90ff881dc194d4163c40be200f0bfc1dd36799ea5a4606,0x36378febb20eef8de64a81c8d0ca38467e233b0466e12333119780f232b119380e457e220710b188c8c463e23810938844c41660590ae4f50597118d88c5c462,0x3043888b2081033840820e9988421310448e3d1eb610318041edb210991c41c721107844176164b5059f2c83bc63731d573106244162167105b8431f5c9aa0b,0x471c846ce111b191beb8ad348d7c46b60391ab8884c240fe048d4c0e49505a3063e461f0711a781234b11a3b20ef394c55c8221ae087ccc420310ccb61940842,0x239711c9836808e3c0a238b11c381dc7c88108213ae5ab988312217104192c8ea0b4e378fed83fe0ef5b3cc350391c194708dfc46f608ddc246e6236f0288dac,0x23bb5708edd9111d588e9c07a0238b11c388c08ecc03933f23af223ab648eec8e9c2239b1191c048e8c47031088e7c0c6ec44712040c40473604]) (by decide+kernel)
def stopd8_11:=stops 40 [0xf0140bf483f80485f800a92bc04e2bda002bc006b95e00c17e02a17e0032cbf0010bf01d0bf0070bf0080bf0b1005f8010570010578e3962feb0e397e38e60bf,0x3c5f801312bc03c2bc48c015e02f15e01c17e40017e1163f8008b2fc06e2bc004095e15600af0110af0014e5f80945f802c5f801332fc25c017e02b17f407]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 1542 2287 [0x74bb42beb3f48662775124110957d3589cf8206d58af34522be6e54578bf9a82d5a3bbcf7a44fadde4467f5c4d7101a6b89c88cfd1182415710b1cbc2eb925a4,0xe63b4978f9cb7a51b54ab587d2ef483aabac4e8d59b4e42850f0ac71f6243b14989dc425c1de9f4421021bc4cf78ec14af4122710cc8e0b5e1284a12569d6924,0xeb04898f4da9778957d39048c5913108ec4971114067b7a4749a21989246198ec4e9c82462c898eed12e47afd35e241da7772248b226089578977c82925e9518,0x9911c6fc1dbc0c86760bc121b4824374dadca033fb3a778a72248b2263b4170d40949e90ccb7227d10ef226279e91eb10cc40826d426278ecb32d05e075890fa,0xec8f5a67bc7791c4369ddd227a6b409253c825c362ed38ed11b9b55a71c766883981a1c248bd084abe90a275a3bcf7d627bb13162557d16abc47a20de068302d,0x5bb0247aee3808bd8eaa4762c91d704da2d578841ec0d1e97bbcf7d6278991c502ced220cc76094e253b5028054e09d97010771a0d1605b77aef3de0a44f048,0xf4115a06bac23e90e270ca063a223a457887634a6969156228a5303cc5523fd55405bf0dfe4771a6bac8fd791312eef57c2f7c2131dda91723f40b6ca37e0d26,0x6b7173a42d9bea27f605c708281744314a0b92387c781284aff5794591d044c591d91c48243692090dc1345f3df2e9292f069702e1857d3be31098eed0be4447,0x133de7a47ac4204899ef1d82f8ef1f724627492388ce5bc047497d224127208ef1644c1b5276849707597a14375c4fa98e5693ed36f912083654d49463967943,0x2e84c4f1d8903a51514493dc85d247107f035b8112df56b0fa5241dacdcf47246bca3d2c42d62f82840d425f9eb053b149825dc4882e81de98e1bdb313e88779,0x4590983b010871a0d7e05d77a9c5ee4d53ac779efac4f1108c9413a726b8ae0a8c65ad7b282dd51447f32aec420c0d76ae24732d4210e88b2263bc868850209,0x81b1c0bb65feef3df589f591f32abb42f8a4482ec109b92da2910f5008b0ecd108b03618dd2ef13ef053489f591eb775c4c45f11ae241444a0116426ad4880a8,0x20500c0bbe5fe88e29048d2ebb4f9103fc482017452496b880424c0d9604284c10cc2f5ffaed38bc5244f145515d153925c651e851232aaf8c0d55e213ff0847,0xc6110ec4205046285d021b3de411de44c77866172382090437a74cf78663b043ab4b2a549ea428e8a452e455e48e485721710970367810e728f828a4a612a3fd,0x476280f8894d368085c0f8aad38e084b8084f8d06d702f3bd42be8348e62bdddde7bd226ed3955f7a50be35a732abfe9556893aabe088f5155d96884d81b4c0b,0xfe4765a214e06df02f78d779ef4a7d647652aec0f2214e203fd64645124153b4110514151782765cf4428c0db605eb5b779ef10ed3591eb4c4f78ef23e44f422,0x2f4d627c89a7780884c7660a23254a4a0970b1a9b68afa14f1d82157ed4f445d4443ea]) (by decide+kernel)
def stopd8_12:=stops 40 [0x65780085780b45780e857803857800e92bc0202bc2c4015e002e4bf0190bf001ea578009d2bc57c015e00214af01a0bf001225fa2005f800d52fc00a397e787f,0x92bc004595e006e4af1130057800cf2bc005395e03b15e02515e00284af0058af002665784b802bc0562bc0502bc009b95e2b200af0090af0060af0150af0019,0x100057800c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_12:stopL8 stopd8_12:=stopg8 (stoph 1959 380 [0x499ac4c86262b13119090e937d968a84c261792a78946d6926f892ec49c6026f7118b45491ec1c916c2f23fb13798d1ee30df58421d91c42d8e03885581b8c91,0x96ec12c58124bf138b89c4c470d13885781b9c1bc823bc898ef2ccb43311665a0d3390ec4c4f0cc349c3c4e162707138190988137f85e189e88e86b0c213117c,0x10ef04eac4b1e254320d0d9ec9cdc4e6610ef226279e939788e4e56c84e0e1ccb501bb88779133dead341027270af818989e3b02703089c8c4e3e271b1e930b8,0xf09685d13ad89d5c47f7e4425c042dc6837793ebbd13a990bc7c8c24e1626e713a784f274b13a390984abe2743139f90212618123939d9103f90ec42cc0dd642,0x9e1c4f064d08a26eb0892cd932563127b84931c3ef0820caf10a03842ec0de649ff4c9dfc4ef613c9ddc4ee62393b79da239ef13c276b04ece4c768504ec6275,0xef1310826ef0843e4d5e1d93cdb282567091b0942cef15f4f1c908c11ff807d824264e1e402f885a0822423522e217e06f71b1049e5c278ec9e4c4f1e278b11c,0x84c9cec4f8613d13df8513dd89edc3b27b321127af7bc9eac227a7089e8c2714ef1474a1cc4bd259f04ad60245f09886181bec3bc590413d279f28eec1083311,0x714099d94078280b0500e2803093ff89fec4fee27f313f7827eb13f389f8c07c9f7c4fb6364fae023df10458669c98e4ede1327d309e3b27cf13e589f1cef3de,0x83f050760a0dc2282f06c76411e1bef141980189c4710cf03818b7c5fc89babd5b4a0bc14159de1413bde504613281f09e5036109f5c22d110cb037f87247281,0xd84a25cb27bc779b28930511e0a22c26510e2883143f8a1ec143b8a1cc50de4f286b14338a18c50be0a16c142bb214298284f22837140d81284b05ca11c50862,0x7840208a32c518e10a30c506e104fb64e9dda37e610d303838140fbc5de517ec89945d9145b9093c28b37a515e28370ec0a2ac265628a714518a27c47c89d144,0x70f5626860a3fc147d8a3dc51e62388217c11051de28eb094739057e51c64146f8a30c28d841265b2a210d70385a5eef3de51b61328d709e515e2394699d946,0x49bbde5266292f3bca4ad913292714918a47c252360a45c522628b30521e290b14838a40cec4f44fbe27a3120388eac6904b86fdc335616d30281ef4436c0e26,0xf0437c0e2e0a63c14c582987053060a5fc52f6297714b98a5bc52d6296714b18295f052b6295714a98a53c5296291f09e528eb4a37c5076f4a50c8a4fc527611,0x3c16fa8b6b80438ddf838d93ebbcf794dd8a6dc14d9931d94d78a6ac4729a714d193c179b3de3bc4ca67c22f8533614532e1da05694918a51c280d828a64c474,0xe46071f24593de6dde53bec89bb94ed8a6ac523eb6143d8a75c3b13c018ec53a623820f94e78a72c22f8538ef56fa94e1843e2f0a6fc9e1e941f843e2f4104d9,0x1866bc2db60505c0875841cac0e4eac77ec710eb03b78a7ec0c8629f737e53e648051b29ef053d6328a79c08a78d694df93c291f65120588ebc69b8a098439c0,0x158a89c54462a1f150784ca86c51c628c714238a10c9150b85ef2a133bc969c541e2a0b644f2927015038a2ec15018a7fcec4c27e313d38240f11f388f8d68e0,0x9bc2795358a99c54c64084a97c98ec0b820969c9950dad109b0944c4a1e4c206c6887781a8c152d8a95c54a62a4f15258a91c54862a3f151d8a8dc54662a2f15,0xb11c43dc1547908095458afc0aa1c9c2a83276a0127e72713139f2afcb808798d072f27d779ef2a7f09e3b2a7b12b7894bc4a564c2a777bc2a733bc4369ddca,0x5546c8553e041541932a0f228cb1425836120988fbc47d6b4701c283610f7039b81ccc910503ef4ef44ade2a0f154d9093fd29db014498aa5c0898876552614,0xa8ab5c053c6c85296c86fd2ad309956784f0ab2cecab1c55863deef14482ecfc8fcd687c66cc2dbe10fb039d9648e557e2abb3bd155b80aacc555e2aab212aa7,0x587791cac1c5606f789957f84f2afb157b90a2af3157787655d6f7a717c5dfef2ad7089ca87c2294f1ba12ae77bc8e80827c087f81cfc15718482adf156d80fd,0x23f7105183e6e220e07474bcaccc26565e2b2b0564e4f1d95918f791cac7cef3de5636102705f042b177beb89168bd2cd54e220607431b2b1309958784f1d958,0x5f3b375685386452b6456b62b57093f5b21a288e56a67622160783015a78ad2c8ad1c56864567e2b3b0566e48ac5cef0aa1c544629e708a55c52a6136120db3f,0xe4cae0c56fe2b7b213856be4f76022553e4544e2b7715b993ca39c14278b81f122b6f093c48b8a0f8443c0f0e064729b5b7c13b89e15b59de15b3bde56c6132b,0x762795d18287b0573e45166016f715cd88e36f827bb05e07cafd15158a57c9e250a641f17a768444c0f1637779ef2b9709a795c98ae3c472b8b3b4e7bc778570,0x545e414b18aeec576e44fe6020a70a16e311c5becec446c0f26010aecc575e14093d08566e1b50227ef2704ecb96888b81e3c0c96b6b27bc7795d590934574e1,0x795ef915ed8af5c8268f083b02b3b270af4c995e7ad4089fdc9c13b2e0223e341e5c0c9ef538be57960af1c5786131de7bc9a3c577e13c4422adb055164ca8cc,0xbf5fe85f12c0f0581605d82132a375a2913fd966a8ecd112303cd8dcb01cef0b00def4caffc57f60afdc9e57e62bef15f58af9c4c9e264b3b0f78ef12be30bba,0x460a8ec53d629c714cd8a59c089ffc9c7641561c0f219b708b738b8a118449c0f3e06532ff140fbc5de2ecb06c849e8ae9c932c17051260b04c8a2ec5dd8cd1a,0xa13844bc0f4e065727e07d39621804b0fc26587613dd889ca8fc052d64161b8b0ccef020af0a2396179d889581e8c16158b09c58462c1f20498e6159f8ab7c55,0x132c67163184f2c5f162d842e258ae778bb0b02c57ae48b14c589e2b4322aa70548629ef14b78a3ac142b8b896258b11c4711401bde0416610cdd90b758b8]) (by decide+kernel)
def stopd8_13:=stops 40 [0x92fc00de007f1bd1fdc7c7f27d1fc7ac7f0062e57800b92bcf14015e03215e03415e00244af4400af001aa57801472bc004a95e78600af0078af00e0af01e0af,0xe1321225fa20992fc354264bf701325f900992fc29c264bf941325f960992fc2644ccbf0970992feb04c97e60264bfa81325f86584c97e10264bfe81325f9c09,0x5fc7f0ef1ff404c97]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_13:stopL8 stopd8_13:=stopg8 (stoph 1416 2842 [0x55118f50ba4ef4e2a5ed517d3b2e226e07af1b489a44f3df591d2ef40bd245da82823de27236a086154508aa10bc6a2f10b77844cc0f5637f7a44d227d6474bb,0x27153e1944d6360bb4bfca48d4b7a99752ceb59bd53b2a8156d49aa9cd620ac53536f8a8e098760382e238cdf85bfc5a227607b3032d852920a48ed191d45112,0x69ad85ab0d54c4f78efc89e0a476280f8894d368085c0fa187aa6c45410970113f1a0f6e065f7b595891221314922f7a5de21372f4b2e53854a5525765785825,0x2a9e0ff17031688a381efc0cce35de7bd84a8ed3591f1caa7a5021100ca289e1a8a9c246a9daabf3d4eaa9c4f79a9aabf2e7a228607bb0331ada5de27debf547,0x142b08a781f1c0cd677c4f1dd2267bd0f0a0be8769156ef2d0590d14474bbc05c1c229607c3205e83e913142f8e0a23fea14441f1789e70d42d46aa21f1788c4,0x4e0be25ef56871d45e7ad4413df910045939688a981f2c0cdeb69131de3b4d6474fbd2269af21e28a47698b955d7d4a24e5516b53a2a9e271ac8e1ef04278927,0x2a4a95cfe5da9ef63aaefcaea1f56fa7115b03e9924514aa8971945093d52e2a18f54f4a2a223ff8a0407f8b858455c0f9e36ef4898ed3591d29e27fbca95314,0x1ef13c522f4294c769d15fbd5a0208c6558dafbf2212e022be341f5c0ce6f44cf7a2850fa52a605625489e492a48eeb14e2898aa04326b5bbcd87cfaa89edf5b,0x3ef8dbbeb129e3b4d6c4d58aaa684f8b42372c32a04259544bdaa352a7754507a89c567afbc338a8bd0045938a178458c0fb606771ff1de913c769ac8ec5d7de,0x4df1037487134818e884d22bc763b5c8e3d712bda6dc2d49b8a05d9786213124a12bd245647476084c4e44fa471de2284de144e07d2667a293cfcd55f9711670,0x1d83f7a3823bf2205e34ce04dda77abe217be2304cb44ec07eb470412831084262121dac6daf4b04918074a07e7471c8b20a405de41fe56e9191c0440e9420da,0x244c4f3111d229c612b68918244c3626276095789b602ab86d2b952e39629c8e898240893c5caabbfde3c754c2bea9eecf7bbe1daa715d53eaa7a395602aadd4,0x9b14eabba3a54854450489823bf047626212284f089417b91277e19884f12213ae263c4a149b12af823b125c01fcc88e91418bd22a945db41e1afe2c46cbe918,0x40ffe13c1219898aaca01de128e2d5f36853136c4abd1b77864a018244f223df5c40923825066244268f78e608ec49744748a13bed14bee918244d06603fb908,0xa5932a6b8100e4e4427e44e558577f221de2401884c1571090ef1207444c164f4dc369ae040192091bc47bc43a262ab2a7e99865550ab476d89e44c761b9e85c,0x12411d91c204d180a48a15f0336e58a507a4535895a4882bf28d95455dd695342f6c4713231433040587310efae21ffd2b2241efc82fda221018898ed24bd27a,0x3b1228f20a110f682bda9a28203c062]) (by decide+kernel)
def stopd8_14:=stops 40 [0xaf0b11057ef3882bd2b4415e36e20af30110578bf882bc3bc415e203d4af15f1057887857891882bc4162feb082fc44e2bda082bc4182fc2082fd0082fc6dc7f,0xc7f13f1fc4682bc404895e88415e1aa20af10e0af2020af1014e57ca1057882c57881332bc25c415f58415e20c15e22a15e19620af0820af11d0af3820af4020,0x1ca]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_14:stopL8 stopd8_14:=stopg8 (stoph 991 2992 [0x36441a0059777b3e455c2eeb642ee71771b2176fb255f55923c1118176d80d10573523821176b84219f96f5ec48e8312de5da6aeaa3d4640708175b052462647,0x170af45dce1110273e41066cf1d32f133b4233f12f0f178582ef7025e0e2f03177f84433050bb0368510c01036239a26e5df62ed311bb13c9575473105dee2ef,0xbb3ca5e71df5c2f37017998111cbcbd90bcac67f5c467e5e4e0bc8c21baaeb5a548e5e3e103164605e36f67a088284857a11f6af8287f46bb72d0a15f59fa2f,0x5645ea62f4f17a7ab1ad7b5761b132cccfcbd2c5e8e2f4311d0287ef66898287608275b489977b8bb9df6d48e5e7e2f3b6fb5238286e08231a26904beaaad675,0xe105e42b3acfcbdec097bb9204e7c1066239a5e9eaf2a5e9e7690267e6cbdcc17b78bdac25ece2f6317af8d7620bd6c5eae104110361a228860081b11c511c10,0xe4c5e8633f2f8f20515decd3dfbe541453041dad97b98bdddf7548e5ea6aeea5f162f876fd523efb50513c106e344f04414245f062f7f0af423ed5f1da144b0f,0xa897e380213c4745f862fbf30d57625f76c85f6e2fb30a0deea28b612faf570beac5f4e2fa30097c78f6abaac702f4367e5f3e2f9b06647c891b0cfc7797cb8b,0x8b1bcd47fa6aeaed0011659fa2fff03fd17fd87f2fcb20132f17fb88e3b108467e5fe60bfbc5fd6417f38bf8c5fbe2fdb17eb8bf4c5f96482fcf17e59d86c37a,0x980f93b301b05ff60c05c6026300f18058bedc6f151c1b022e2e0517c3f8421820fc268e0300711d648f0cc2f77018018147ad615345f439887f12fcb05f6600,0x77aa07f084777e27d8f523982d8c15c3b305358d53037182788e213cc12c608ec91e6086303f2303b2301f0981b81fcbf3c18198302f18158c09c60461cfec6a,0xfe2f577bc860eecfc77d595ad6a18398c1bc260be10c07d5d1b8a318212c21982b4d6afa9a8dacfec7a980fad85fe6306b02010c630670c702f731831b3982fb,0x28c0613ecfcc26c1b3de67e47309719f98458c24c611ec91c47bc5f422308b1837b2181d807f362610e05e9d86106307f0ac9bb545e004585c6c6c8e60f6405e,0x19630c717e98c30d90519c10ce00ef185f87627985d9185b85184db3f460e6118218c0fc80d86eb50dc2f8317adb3a77d575ad2a616630af06156c8614e111cc,0x61be238660a39821ccef986d8762796667e08efc821b1de5999f986b8c34c616e2fd7186780beec2e3e051bc10de4fcf7828d6086b5b36aa5fe62ffb0b9388e6,0x4311f188d9647476817b31170198898c43c6e958f5ccfc362798858c41c473103182581477043bad9ef30ff187d88e61ee30f318778c3ac61ce30bb18238c38c,0x420dfefd37030e8c4dc470df91099899823591d111f22312f1895841b70c49c19b9bd644c1ce62460]) (by decide+kernel)
def stopd8_15:=stops 40 [0x5397e14211a5f84685497e11b38bf6811a5f86b84697e11a60bf0811a5f846da2fc237a17e70234bf0e908d2fcec46f10f1bc43c7f7311fd32c7b0b71ec2dc7f,0xfe5c63fef48fe9723fb818fe162e09f0f11fc9fc7f0b19c5f858b42fc2c4c17e16210bf4411a4f846bc2fef04697e11bb8bf08d0812fc2ac234bf8811a5f8468,0x39d8ffbd63fb9c8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_15:stopL8 stopd8_15:=stopg8 (stoph 882 3150 [0x8a491a534da172388be855a06952ffb878e6f1310e8ece9438c8e206f49498eecdf589ac4826bac3add4c73782f898ec49add11220410b80116035591a5d491c,0xc447048e825bc55fb034d73dd247363bf67965fdd2091c763a2112de799e5e45e51002c6481bd292276474084a12ab126f129d61a6bae39bc1206929d048a437,0x4b2c51215815e16214516f46d7209520624730356f424dc4ba041f603a2c994d3e503c425d7ad2b428412c22918240c4b309972352888e09ae082132fbee3b6c,0xc365c8fca2034a66282e4665111c135cf63b133527686652e1ec43a24704899a5bc7206946e092086d39048e3b13350ed816b8ab8848811946055ef2246feb8b,0x1a46855ec720e454543a02257f91c13ec33109827e510013b16f44704a662c8842687451edb9a798a0b91f9444748e65b0d1443a80f20a0196f5cc4e8096f3c,0x1efd79106eb2356cde90d8ea40c1ac2a41fe051ec10f6134b252108355ff2d032fa6b818ccaecb2bbe22696d098342a3d98500cb7e4b6222620c032de8105451,0x81e92cb10e822c86f2382f821072e4b1d2de08ec4d3925f1d8c1187557ebfafa838a5f74421fc470df1a48392304f61a24426204e942609ae242b04560904d71,0x238204b31322523b06a3f5e03238ac3a8812cc740b03b12a08e89b78be84136c5e7b2c34b04894914750819150b12bd2d4840c2f37147f0441a5f6f1644f3d75,0x2de932c8d4711d238662445bf22134846874447122b78b226092b43b917b049582]) (by decide+kernel)
def stopd8_16:=stops 40 [0x5f86ba02fd0182fc2202fd05a2fd0742fce202fc3a5017ee4a3f9428fe2e63f96f8fe22a3fe828927e714497ed0a24bf305125f842892fd3346f3e11bcf847f,0xe92c5f874982fce0749763422f8ba8be93e3ff41fc5ec7f40f0bfbc80bf20809f41b8bf401025f855a02fe2202fd005397e14280bf401525fa09c5fb44]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_16:stopL8 stopd8_16:=stopg8 (stoph 978 3259 [0x5bff96608ec4c546268989ce1bf2247312221d89d71237d708b42c72f4ba2c121ef8837e443b9111685a9607a0d2f8b23048085bc48976472de2758e91f22647,0x670c2e5636111e0de089a40c763a472df1a4911236e2433737ac89839d20656b23a3b11108290de1b75cf6957b8a8422e21070635ce2de471118a418222c3998,0xa683e5e0d4bfee0708975b1310e8a8b23043238a13ae5682e95591a5d11c352d8a97210b0ab780ce39d1487044993f420de7bec038719e6247157ddb35f5070c,0x75d7052475efdd2081a760ea46c058c5bc74571548e90123591200b18590304a174506f112991da1982170de236f123d54cd0ba3dfa290522d4a3dc51cd5b76,0x65f2d9f15bbaa4236210f02916089b09a7931d2bfd24503cd79628202a8cac3149ae15282096f4060941b04f4add554efd4466e23da7dc25f23a40c129f76bf6,0x7963a4be274651c30489fb03126b12e92ffb491c847c9c8981ac8ee245d0e67cf55923d79101a7da4108a01405c88f60a97dd0505481ac95821dbc4d7ed256ea,0x13b24b33f0afb80ba16fe8196fae7e354474880d21ef260751006d8a1d7313a812de44b5cc12a7bd71206841c73101825561bf6d4848c35d6591dd5e9d9715f1,0x3454c51715d1b7e446aaafe115fd6a10938844c0d7790ce5a5f17333a291e08a327f6f1cc7e53787ed5ae091eb0304fb4c961f9d41a1451e9b8096f12029c890,0x2c820b6621088e08cca960b5c1aaec84dc426606bdd91648c265c9fad7223d805407ca3e261113106804fdaa88e910d8a080d21ec5e18658e58a1c2c9155f305,0xda116f0459a3378394911496fc16a109d81afb3b045ac115e8c583d505b08ab203c8c84bc4742100a74c22aed07d79b823b49af748e084e8f224434ec84bc912,0x84058c5beb89043b918b72f22417c49779c4ebc521c110b74bff5c628da1c1aaec0e092960d5084fc0d7f9]) (by decide+kernel)
def stopd8_17:=stops 40 [0x5b9cf85fb01dd80fe71816e71817e73c17640e17673b17728e17670b17e72b17e72717ed0e17e70c17e72a17e19670bf3810bf39d0bb09b1fce04d97e70774bf,0x707f705e85f8568fe15bd0bf381ea5f9cd05f86a9c2fce3c2fc48ce17f606fb03f9cb0579cb05fef68fe14a379c0a52bcd047ff83b9cf8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_17:stopL8 stopd8_17:=stopg8 (stoph 1372 689 [0xe349f20442c8ec8c74349b1a4b834931be691e348b1a438d20c398e86c288b174ec1042868e068fe34347b47cd1dc68e60d1bd6c731d46d2768346b170d19c24,0x33c6996134c71a61873044697e04d2ec696e466ce1463fe0bf1c6f94198918c42ae1c271ba1173109510e819b414478d2cc695e4d09a558df34a706946578428,0xdf1a6d826fa9b9ee53b5c9af0d35c8757b2e09af4ec4742fcf141d8856c385634b7672db20eb19a6984644730453a8bf2ceca0ddea0fef2f0749bea3b8eb884d,0xfc42be34bb7bf7e22ee11d9a8d835177be48c351306a1e350b1a8381022043503023a3bae4ff9c17861a7f8d3ede9a7b95e69e641e69de0d3ad6cd39c69c634,0xf06e448421991e711aa18d79a9f8d4ec5fd8989d81a9b95e1a999dd0ba3b0be4352f1a95907a0d49d6d4df54a9da9ec8c59164763a1a91b21a8f849beb90404a,0xba2926117b103580aa25bc46ade356b0819ab38d58c097b355f7b86ab6110b23b1d0d55c6aa64066a9e0ccf7ee12fa760ea1389821aa595e1aa38723bae1734b,0x8d37c8cdac28bf5c142b8b90b1906986756446b06766afe9bea6af643a221a6da6fa8af710a14c206e3b37d4d5dc46ef21ab981742e88c412fd30509e2ea6fa,0x89bea3a0834e76bc48c0e5fb6285f10b58469062d90a1bdeb86b264221069c60285b3b0859daf0d31c1b26faba46ec1d937d4d63c0be1bcd62c6b0e233563082,0x6dc6b660d6bd1e6b56742e39c3cd66c6af6744f6479ee1a738d14c28bf7d9ca18c5c34873a68de0d69dee20be70d68cee1acfa9da86b36035970e85cce2357b0,0x301828b6988246afe04511e0a9bea835731adf90ec5db4d49c1a8f8d40c269d60450ec63593dc4bf8c50ce3485bc394e1c2f0d838851c06b7623a1740e40544d,0x9e35471a998d47c6bd634eb64336f064062fe717118a1ac48de35e71af18d77c6bb61d8f149708bfbf9601a81aeb874d74c20d73d6cd72c31e6f46b8ec96f35c,0x4df534ef64361b1b0b805d0359b028469de0450de217312f348b068e60d84def926faa8f21b078d82c06c0e36031aff835fb1afb8d7cd5c357f06bde0356706a,0xc3e36130247362f3b5c46a9635370b2065fde2e27143b891cc3a0a4d8460df8b00543cd8ac6c4e0d88c220a0d15c222feb094398b8691e468ee10d87c6b36741,0xcdcc640e217b03616363f3b149f08c3be95ffa86c46135af1acf80d8ed93228d3cc028085dc21a499d347b06c6e76226faaae24217f98a1ec689ba7683633266,0x47f08e621d814458b9b27b386624e821b13a9da86b661c8eeb88d25c1b9120102f9c0d8ec981e2bcd92c1b23811dda3a26c86238ed3340d5ac6aa6352b069ee0,0x766cce366314478d97c6cb64c050be813587205098da847dba84c35d99fd0c0d95c08ec8e6ca64cd8ac6c2e35b71ad18d60c2028d3ececd16c885fdee1a4d9d3,0x9b4188c46cfe051a658b9a6cf636771ac98d62d5c356f06aae352f1a918d41c69fec866ee0c82c43061cab0e1b86c3c08528c2316f857faa6ce646cde366b21d,0xb30da1343b1d102030d9ec06bae0358f066086d1e043b1d11b3b80d74c20310ec7433120435cf1e6234cf2b68421311d8e866170176b86d16130d72d904da1c0,0x9f2c898adc862c1b4d95e1b4b8da4c8110b24704337f20bfdd6e5c5e28a712418a28c48fe219310c7870ec362e1dc9183b6e6bc4144fbd03b66223918081b058,0x64363b08520f46c3e36130edd4bd8c6022914579d8d218402dd2385156407374e88ecdadd6e80eab3236a2a1b5980dabc1b558da9c6d460cc12cc8c43a8336]) (by decide+kernel)
def stopd8_18:=stops 40 [0x5f84b45f9988fe34a3ff40f52ffa682fc357a17fd1e17e247d0bf2dd0bf69d0bf31d0bf0cbe85fdae85def88fe99e3fa67f42fcd0c7f343e85fef7f42fd30c7f,0x12f1fc4bc217e607f0860b70860bf5c3d845c5d845c5f8c1ec60fe30217630217e102ecbf503fa8085f90b45dcab45d96b45fd6b45f98b4]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_18:stopL8 stopd8_18:=stopg8 (stoph 1102 3502 [0x1da02215eee862c898a4cc4210ecdddb410280f18eb9ee3615e0aa6a218b0248e3b6ae628c6b88a0ae48d17ff22103615e0aa6a8cde5bc76265056915d23a631,0x8102b442853eab96e4408e61395c8a3368783abb03888255c10a0abb8f2223053b1348c4913a223a5310182fa5313cc377509ab53b342ae8a48e3b4cd0750809,0x90d902d73d11130743313eb89a879103a44a28409246243315a01c0eb881d205439881116c894b3108427ea4820921be44888c41be5fb9116f58b2475cf713d6,0x8717521ab208e712f4ac91f93e163048b1da4748f8ba90d38867c2a38708e30a120b2212394081a4433e4a4a76220acb0e918a5c455d90d18330463c11be0cc5,0x4e409df0abaebac8e2e32a690e18332312302ce7af1f504764b23e42a294e1193047980b5c3a91cc4824886088ee4b78662410ea0cc48658887720780d7135c4,0x9d4862c8988125c6785b992489d4bb2b1221cf245282b9447048f23bea9e55d3ac8f5e5aa491ee62a68e5f86c7c33ae177364048f4635a0c5e126603cd78bbf8,0x94fa7448ba44a1edaf5f521cb0e21922efe19db0bbbad84a59cb4858d2089424dd6849bd674f521c706646831acd0e2b01e24813be8c124c291392baeb33d248,0x4a4891224a12575d7ed6152a4db497feb12ea6b1d912a46eab455feaf81534873c388eac094f172b42c633fa05e1958a44a1460d4aebafd4a48affa6dc79ee08,0xacd15a46bee54924c476e21b35ff1b2725d488cd8240d18894d3b404ad498ad626ffa4440a7289055291a852a7ad52e435e43646491c677ce8b2d81197047fa3,0xeb8712c04aba297094500c786955f16314e48fae26b8f0a2fa2a43a62d8bbd904a9837c055923d0ec60d6242b135d64168a7a96754aac3a545c28938a8ccd61a,0xf27be6c1df20c781e2126648662407a44483258b62c72885063b82414e53962536a35f5fc2a886dc86cac233e090746eebc91e242b120ab1146a8c515fa6a690,0x6b23c482ac4822334b43a2970345f4208483c8907a8d09b23af7eb5351b80db8256d2f1062c89bb91ac8e880125c17462382114dba63431a54dfd2be9b812368,0x4075cad253a9208a68428f220bab9514923d1b54d097034242d182f03122]) (by decide+kernel)
def stopd8_19:=stops 40 [0x85fc4085f840a72fc2762dc284216e14210bf0858bd0858bf097085fd6085e840a92fda042fc32c216e685f08689f0868bf842fc2084fc2085f844d12fcf6c7f,0x31fc207a97e10274bf15f085f842842fc204896e10244bf4410b70d5085f841312dc23c2fef042def042fc2382fc2782fc8042fc324217e13717e10204bf0ab0,39]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_19:stopL8 stopd8_19:=stopg8 (stoph 1319 3659 [0xd631c9ef881220304e443a2482c752d94978876c04afb29481ac608241479251722c91f9124cdc8291518d7102b15514a553342e319bd16f494ed0974123a531,0x248c401a450e449e28222df2756c8a949b8926c43761b2f0e82346090f467bf5d609620de4581529a2888a89c57452a4aa94998d21df0e29842f160258d9ca41,0xf910f38715c33c6178f5b096b7a292b549f52a5d6025bc89630348a7dacf69ad64a2c05e70a08a4b2f954a9f45b706b28d4a4ec43c60c259c1b22eb183ea40f1,0xba3135d7589ac6450a8aa6f5260ad655b72a5286249f11dd886fc18d998679c31de17930b2f8469c12268cdf5d6252440cb95315615995c96f97a14496ea6949,0xdc4c6478796088f25c2e4b5048f812a2ab247890f41781890f6e5ac8f4da5966c405011304ed160a5c4688f7c7208be247d7121f1a46d4d555794a3bd121e048,0x4c29b984ae93a54a54c43e60c46ac124e25e5656307d50503f22500691c9ef8b220348df910e8925b294f10f790491a32aaa09148203e353854294b7a10f5833,0x1cd16b9c0a088d05a8844891225bda1720c52928aa914fc5413b56f5a94ab8928c10fb84f71266a5a56303c121a4ce2937c82fa2c8e51052ffba0c55bc4f6f0a,0x552a28f4a2bc149ea8a0c5e14af90a578268c00a38bfa89efc7d61e904fbe2e59baf2c3a5262b12b92a126aa835553aa682a214ada3d22956099f0201f582052,0x6078893e918240dc91f5c4850591021dc8686647884094855858e5004cc0fa29415230ac929c43f60520a598269c26a62dab9111722072223eb88744462810ae,0xa40f1048d2182055d509d494b58880c0a414bb04d784d6c615722c2b6299c74aaa9255887fc0a5b826ac26ae30eabfd207824c6560a48f0505042793f9506a4d,0xa94b98882c0bcd8530c136e136319f537c91e15a8cac1481e93dfaeb87ca8cba8ab856b23426f905d051d2b6a92db6d5296f1103817970a5f826cc26be316a9f,0x86a28f62f092cc98f42996f426fd9c40f044690ef0a1a4a084f41422ab9052084208e96d504a5dc441e0531c1376136719f536903d33030442ef537d128874b6,0x2042101847d410a40819851c2510a5a8a0c5e125b850a67bd09c36734f7e3d3587a0e3f28810236b9111f5c421098a4f7c5656851c952320a374a8e05d25de52,0x443aab31080c053923f0b156d8a209f947fcfe921bed9440048dd4a42d429aa257ef918543a9eb9354a60c497e27f0534c235e09c7049b8caa9c9501231efa10,0x90d86462ac44bd4aba92618149109814db04e784dac6f5502082b0145dc8aa855d67f3df06aea8530e7717e7f0535c1c272c12761c91e90df90befa443cb310e,0x11d70d96b886b852d722481f5c421019a08837ee299c74b8a92638885c0a6f8274c26de3b2a7ff247856a32b05207a44fb9164482468df910ee4348f481f5882,0x17c439880fb250e8361aaf6aaf29935b94236609d70a1062280e9a03d647440092e0bab]) (by decide+kernel)
def stopd8_20:=stops 40 [0x2fcc07397e2323f88c982fcc3a597f50244b7bd50b70a1a85bb4a85f98a85b9728de2f2378bc8fe4d23f841fcb6c7e8c3f461ff7cc7f7071fc32e717ed032cbf,0xc4e2fda182fc35cc17e9aa60bf30eae5fa69982fcc3aa97eea660bf3dd1fcc1ee97e50e3f943982fcc3a897ee9e60bf306825f8ed8fe3b660bf30e9a5fa5098]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_20:stopL8 stopd8_20:=stopg8 (stoph 849 3793 [0x8259a31065795af6a67b50a69c49a629a31267901e031f605eac2f4e40236eefc144c09668f20a33fa598988a65c22cc75332d0d1cc4a66479c0442131d892cc,0x8e0f045ebc8277c4704934620791240fc91b3952382092080b395c81d7581f58236e0513462f862f15e903cd7b2d58c1786ed224a6cc9d6af0f044ba9d7aefe3,0xdae40d214d99303c63fc2f6e046fc13e68c0f49662680d09ef4607d70a6bc3a08dd827ad1a3df55c17c23d060786f2de08981e9da185abb181891d58a6ac6834,0xeb29c309447e4489495df96a343497d1d89918a58c5e96ab8224022b3ea2537ef44de4ce0827ec95b4a98c04414021a40f7608e1827dd181e2581822607e48d9,0x46cdc23960a0305cf8125d90451b80db80f00a0b1b34b6adb2385cf80bc89dcdc8e93635bb871b84683c092e0a73c08e3827fc1cf7f206c5a4936c9467f68b23,0x70ba30662093324242e7c57ec281d6c74ec4712900a148910886c3525971f85b56d9bac8e9b0c591335d91db8fc06cc2c8e9bbb040f23f23376c54a74c68ea58,0xb7a8e4427905f2aa5db701463d43c13aa88ae5a853ae2e443e112e91c0cb701b6bdc4527d5b98d510e816088fc892b4eaa923a198141e1ac5080db80f3668164,0x48e94eb89227941ed235c40605ed5253a0291f61e24a60836e1ec5248fa5553342e8cfea662f6022605ab70d04a51e094913ae223c02c43a1982250e9b1addd,0x46fd114389105239890162f60684f881223df04ac81821e09c8180168f7f22ae2034e507b48b66212f247884c0d10459041370368d42a99a26e181875312a21d,0x2b8bda1cc56e8d040fc2d5bd70d8b22c8ec4ddc33055a39d20d60a11]) (by decide+kernel)
def stopd8_21:=stops 40 [0x60bf30f0bfbc60bf30e0bf31e0bf2060bf0c9305f98dc5f980812fc2acc17f10c17e6029cbf0a1305f96305e96305f981332fc25cc17f58c17b58c17e15260bf,0xb17ed04ccbf097685fb4ac5fb49c578638fed031cbf689b25f86b962fda06b95e78e3fce1fcee47ea43f521fcc07a97e60274bf15f305f842982fcc04897e1aa,0xd0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_21:stopL8 stopd8_21:=stopg8 (stoph 826 3848 [0x113c3b01e0896ff608207819662401a03cf11c80f2210811bc3315db50a78d688f7478de0c3d919ee20d1186624078d6478ce3c6316a1d16446588120221303c,0x8b2275c36b890cc3c8b1e4387310e9665b048d3a1e418f1fc1e3db4b447e482c43afd57223c770be2bb2a8a79c49d60478e647886f619950c40ade1e2408ccaa,0x85f0c29de0a1b1e5d8f2dc7966426f3c53199502edc54a9fd716476b849de14eb6442ff2c5108f2bc795603ca767c884eb879463c9f079363c971e4980f23c19,0x98840620842c88406080e2132ccb6091a4c479b662c389447884cbca80aae2ae0ae620c730f35c79a63ccf01e6583cc708f30c4678ee106654d9e5f8219a94f7,0x473cdf83598174d18660ae620c093dc29e6c883fe54a23d0f1e85847a0e3d0301e7fb3879f63cf75a1e7980f3bd5c34f3ac79ce0cc3ce31e6fab884208f7c55,0xf16c876239e06b3462f41e9595f0cf49c4706430444e3d2309e8f8f46c8f45cafa3d1323c572bc76091c174c30bd618aa9fea81dbc0c864445e222b21b3f2768,0x4cecf52c224fb2230a235b03c4c889c471d828f20a110f629266bb18c302f6a21d888e10264cf51d9478be51bb2381ea183d3f03b783d3b07a6e47a6648f4bc8,0xd731eb79080e44c4dcd885ed876266866225071ea3813d331e8b80f5ac08f59c37e7ac6ce27abe047ab60eec1013d571ea98f52d189b47a9e0a2720e91e978f4,0x2b519f6a28860944c992878d190b0be38dc474c1456164740cda0f61c9a40a218f60d915e446635647442c8ec8c4c47afe3d7b1ebb9080e44c4dcdc7131d9a23,0x98b2067b5617497eb8857ed4ed07b4e2e8369ddd35cc2e0ee3109b0f5fc99a290ec3da3467b3e4c108f66c7b2e47b2604f63c208f62c087afe41ea78df46510c,0x16fc87b9e00cf72c7b8e3dc307b246a1b04143b14981edf9dc3dbb570f6dd5c3db3065084837a14c7790f6bc7]) (by decide+kernel)
def stopd8_22:=stops 40 [0xd97ed136cbf69a0bf681225fa2685fb40d52fc42477682125bb41092fd90eed1916ec87f68c8bf68f0af6978af68e0bf20d0bf2071fda10397ed029cbf6928bf,0x2138bf0819c57c49c57853ce2fe54e2fcb4e2fc25e717e15338afdfb9c5fefcce2fda0fe38a3f8e2ce2ff7de717e67a3f99ece2ff7d6717e2163f885ce2fda3a]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_22:stopL8 stopd8_22:=stopg8 (stoph 1168 3956 [0x20d0d5464a93fc85c05641481550a25170911d84dc4907f8ec8e9744e907fd63b4c1120142c8877ae243310843b5c36b884091131d890125e468915007782e90,0xc4454d3b2e068517bd03c764694c03f60843d20af491489a1026ea845448dd821ed1f285f18d124bb4670e80eb890cc4210e8204982506fc8910e8a44951ac89,0xe5692a8f975251f1a447e1cb70e2f86d1c44660491c42f9e0385198417a50a74899168dabe0898efcb11fe1988bdb941a01e4429c44c0411729e80885c690a8b,0xfb4eee1f05a2cbc89172a608170151e9ba2da2136332b52fa154cd2bac426478250621084c45f28502c518f108ff75221928bedfe5286a5cd546a8843b2300f1,0xc854a08b943304552a876261986e4aeb02e5325ad2955156156940aeaa552abc5591eb4ed6d4ade35c22bead42523275d6321e17d3478a7b8475c146e02e7569,0x6e54ef89c081442101d71066213d15936b903f6aa12939319130beb814fb08ed828ec05d60f101a4232a01498a316dc0d88fcb04bedd44142a752a52e54c330d,0xd20e398f8a59888f9d34eb84cb91018204c7720650a70b5cf63b4a704050b5c488876262c850b5c34040f2260da8d10209131d81428a497a48d6940524aa6b0d,0xf31268204d9c4af69ac3535c4c02e48edc502ee70d0a083309a40891d915e91140ba8159238efddfd5083304a5e4c94ac44961b4f16e2fb634cf1808ec4cd06d,0xbf19479c7d882051ca09a0b74688e6258aa2606e4886ab2248edd4bd8c79112999d912790da992477519e304223bc8926170afc37224255cce98813d8ec136de,0x9d0bedd243520df333a620342f0f15eb4d56aa8a05098da93b36217b6238ed33722685ed0621340d68421d06b899050483c8c56e1ec7eba929b8d22470248e08,0x63b04ce479124344884c43a2003bc44a5c4aae129f88fd89112afb70d4c66479c17c124344f70b1991e70720a03690711ae2432f0b2f95dc7ec7313e440a6627,0x268df5c43a213f2c52e3b4ac96884ac6a868895e163b02858c6a9822040266769f6af844a65782937ae596096fa8bb48209d393245ce023b131cc13474426ee2,0x98eccb4881476f912436c7ae4482]) (by decide+kernel)
def stopd8_23:=stops 40 [0xaeb17f12b17f5829cbf0a1ac5f84bd627d3247f3c91fc68c7bc43de21fff0fe152f0af2c1525fd60a92fcccc7f2811ff44e2fe704897e8a717e1ab38bf7138bf,0x1707f0c31dc9247f0b31fcb09993fbfe3fb858fe98a3f8cb8ffbfa3f99a8fe12fa09f7091fc25dc13e2363fd6785fdeac5fd6dc5fd60812fc2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_23:stopL8 stopd8_23:=stopg8 (stoph 1069 4013 [0x67e5ef79102102f8734420377131d9f958ce4623eeb0200918fc9c7e463f1f0689f8db221303c8877d29eb880c42623507b417762679801160310e67b1d10997,0x97c8f4291d6c896c47179f9d9020fb5cecb3045eabe1cbc8e228160225b7a8fcdc9d8882f7c26466d0bb0502c16823be0a4306612a18434fccc079109d591b42,0xd7e6a97318aafc4b862abb12df8226f1135831b5f0cf985f9d923408f18293de899f9d88c7c5c7987e8e03f4302140880792de5987e7ec904a8a8a899192a388,0x8cfb9d166b023ce0a57461fbf83f7b07eee3f731fb78fdac7ece47ec6378291faf8499fad9044ce3f57067ea648fd3c274fd2ceeb84957225f5c9942238ab9c7,0xaa41c6d7e5a97338ab1c4b8e23c7113b831b671fcd9d3f9708f58296d1a13040fe4c7f1e3f8b019fc38378881256a240f3d48d71d50ab0c5c89cc86d8c7f0623,0xb8ca95678d52ffb918531ad8988744078244ce0c8e20a4249d444de5596444f6436d611ef052fa37607f660febc7f563fa720fe8c6f47f3e47e7e885094aa1e7,0x80cff1c0045ad3dc39fb18407f86b7883f9f3b183c5d42ad77a0742040fefc8feec9d10de08a68428f2085c378a3fb711fe4aa6685d1ee3117d018da0851ac82,0x61cc3f8f00fa1b9fb9804ec5bd1181febbd11fe983316476b8834fdbded70fe2c088cff3c092e7813fcb7b3f6b571020ad3f675b4cc744096f0cc4bab90fe1c0,0xff790e822c86f232cc4087f66045b3f7f644210987a21212daa11fdd842033feb07f5e008b7bb4367fce0e7ef61c887512e985fe7eee101ff188c0ff7dec47fb,0xe14de1031ffcabdc09188abbc22cc740cffec55d610e87ff64847db6ae2595420e26bc5540ab9c4bae228f114581b7364423e60a672b7a0ffdc981ff98227f1,0x21c918ea56f043da6045361000c7ffe43a85648e0e4e22a173982b0712f18ac0c4bbe22a3114f81b7b2177246b20a33fa598996f272a064655f62293113f88e8,0xdd825bc9fe460270b5f8aa563e25eb04566047dc14ee0305f1cc470f557cac5dea0e19b882401a00383fc31be345989888c0f032b0f114d88e24007570ac2c3a,0xb6f079aa22e12a15918b915b85201988e33fe74100bc900ac804e48046401f080364203edf5529235124f54aea8de29200b849a00990455e400f06801616474d,0x45760c6e0ca5ff703853f822af0647110201f847dc67e513ef595ea1bf83a973d8ac9c4bde03c648c2fe614ff08fd829ec05f637884f20a01d900dcedb80a4aa,0x20299013c2809617d0a0239010cad09fa86a9554bfee1cde263b1d25f235c154acac68]) (by decide+kernel)
def stopd8_24:=stops 40 [0x58de4d63f9328fe16a3f8ab8be20a2f8538fe5763f8df8fe5c23fa22c4f96785fde2c5f902c4f96dc5f960812fc2acb17f10b17e5829cbf0a12c5f9ef8ff7077,0x1931fc38c7f201565dc47857a518fede23f8e18fe27a3fb5c8fed6e3fb878fee1a3f9838fe7063f9368fe3123f9198de4663f8d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_24:stopL8 stopd8_24:=stopg8 (stoph 1172 4117 [0x248e5e6e4cd0ba33fb5d728b84a55d4c0aca5598eb61d702aa62ebacf7c6eea6ffaaa5e662e7f1597897cc479e1a030c9385fdc2ce6150308ff82a0c05fe4869,0x609122c8897fc084396023a16e70a6825bc730cb082c101a4730acdc044a22d9c2865bd7313a025bc19bad70914101a72082527405226fb78a71531036e1bc5,0xc58be88c6dc10da8345569ab30d6d2aa107fb502b43130388afc2340e17fb0dbf21b2d711bd09721301830b042ff44506b0520609ce90cc42610582305145bd0,0x2e8315a78985c2121507090182a2c06063051d10ef8605e54260f570c9445b4250cb7888c7c6c222620c032de0d1d5670982c0a4330c97224100680a21981a16,0x5a2a87480da12b573b03a48061788e2416030b0902060a4e88602c2c885d88a2d534554a030bc31ac9ee82b533b1def08370e0cc48924672297351a7aa107fd5,0x30f15af901c30dd6cb31d17c1089d63c9ee215ad850746e28483c064be2c8ea6bc76474c60be022a5f2f8608e8a2d55535ab2b5b54397fdd8873126b5516ad35,0x778034570ead34bb481e3a24316c9ae34888d4696a56d608b1c0dc79d82a261217061f80c4c6f042255516a9a2ab4d52de56ce08b0c0dc59d8a878484c18760,0x744018b6491eb91e83047437a2de022607e445bf5763c81986382b737a078ea0c4b11d31e41fc531aa078e820c30c308adbc4c3603c42e8a8d8487c188e0c430,0xc18ce031f06615c38489e414068631bd2cc4c04414021a40f762a461223062f80c6c2fa401fb0f1d0d861965795bb8987c83d1b8a8f8313d2f1062c89e740788,0x40a0dda1aea87a406d095c79d81e92018ee238a97831bc0202837685afa87a05e1880f1d82090c7711a04312b8b3b03c33048bc18d6c88441041878e8a938489,0xd9662692469247134068643bd02ba31191d23a573e4a2389232b9b2054cc18feb6ea419880c1040f04771a0342572676078a0c7311d31e41040bc431aea87888,0x175106d2a901b4898bcec8b6c92019262382f4bb48babe19b91c45bec045a62e922045529135104da5520192623346aa42df67645ae0cc123706478051e8645a,0x45c962a76123b064f80cad02547c7c4c6e4070c9b5b4c2a4645a6238be392315ed5f12633081d5e6e2062be248af1d91d3182452040d12151496d507a515d609,0x71247019d82b41b988a4b550211048860a408b8c6a48ec10486538de334faa0993cec992c45ce341b9b570551c066e076b8a1a8d474991c2a7e123f065180cbc,0x97694a5e218d995b06a226d5052444050931576269543835f5203685d84ca60b5240329c4]) (by decide+kernel)
def stopd8_25:=stops 40 [0x823f8a58fe47e3fb5d8fe6723f90d04f8838fe2da3fec1fcf2c7f7111fcc947f3d51fccac7f4bd1fc8ec7f0ff1fde04095e40204bb15b17c6445f3371fcafc7f,0x1138fe3e63f9158fe33e3f8868ff783d4af783f95e8fe3823f8728fe89c13fc023f9e68fee2e3fb8a8fee263fa528fe5]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_25:stopL8 stopd8_25:=stopg8 (stoph 1083 4189 [0xc084dea9c4a96f265f045d606e8cec552c249e0cb3019f9c5aa75523265b0dcf88b8c474070caf0880538a880c97c149af8c51acd50932b9d81c5092588e98c,0xd8aad8497c198e0cc32ff406865fbd1302ccb72c0f725276bad54999c2aa61257065d80d1c1bd0b82c4e4426d54e1d4379331822ef0374e762a9e1253065b80d,0xac785da5164438d51036913379d91819240332c4705eec43c29b8a09cd55ee454421d03b7c8e8668c045f6115bb10561996afe34eaf5d62abcaaa19a3222ff21,0x230f089748f5c40a45d9af4e4d5246ea2c2f3b230b0e639354fea464cee22fb0a8e1c334c22f1f9411018e82915f18ac8bd93399020eed11d31a40818813da88,0x559c2ac60cdb01a993fb7894d359189923a2433bc9ae34b9752c3b203866bad9663a8116442e8586e7683ebcdc1d124d78ec8e98eb8b20a444139350522c333b,0xcef248e081fb552ea3a0ade084d39106f8cb7986982c4f7b9038ea0cdf11d3188b5a9f9552aaea541040c33c174782c4b134b8b11c4d262323118f81bb32174,0x45e3d51ffcb16c3006156f0933833cc06ae4d76f17d0826cb9ae73fea0a6d41756aeb547508186b80b14c4d3623270bcdc55ac19c697dbc5913cf58a85443a20,0x780d7d90501b8bb1556f0408cdc9f491d82090cff11ab7a458d676467e233b037761cc117d24c406867dbd76598996f75eaaad48cb17c4656231311d01c33dc2,0x1963b88cdc474070d070e4556a22de212411dc68b7a12c733b038a127311d31e445bc1556a83d3af4d7ee0882a151d5abad5116f48b1bcec8d0c92019fe23893,0xfc24fe0d17068984775bc15acb26c2aee1277068780d8d91d76924692471347bf476eed40b23c068386858443b232c8b024748e96439288e248cb20c817557a9,0xeaf3d5e5a870d84d4676900d1b0c70e094180dac24412af876c8e382e77913d0988699c8d4509daa275149121a364c634d54f0552e26a81c1703d1e1bbf0ec55,0xacd8d2f2d48b156fb372079051e8691ad966262f40964ac62b22f64d4e40838a12870188526d411d91d31a52f57c3435c6aea84c57c9f540ab28552040b2b56a,0xf19330c179069788e98c0fc88102010101b9ab80575e0bc4833c135b9326b364d78c97860ac304e15870947834ac1a4e102f41a129a768833c07884ba901a7e,0x180dcc598e81e2f82120fd13421f73d700a86d179f95e4d7e4d0782b160d33210684d01e2c8e88034fc923d723c502180540f208981f910ec79032f3b04d764c,0x23751da48c9b2c4d8e42b260d475b4c9b0c2b1e129306a]) (by decide+kernel)
def stopd8_26:=stops 40 [0xc8d47f1631bc6ec7f0871f421c7f0af1f42bc7f1c3f0e1fceec7ee031fc7e47f71d1fdc6c7f7191fcdfc7f2af1fc9d47f0f57857842bc2bc7d47f6f91fdbdc7f,0x3cf1fc2247b0cd1edbf47f23d1fc6a47fe051fc7f47f2b51fc8c47f1391fdafc7f1fb1fd31c7f3d91fc8a47f2351b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_26:stopL8 stopd8_26:=stopg8 (stoph 1009 4259 [0x86220876411d9689518357c1ab63501a1aaef4331303d358acd84a6c1aa6037b0f9180f4918e936b92471597094b8353c06ee101e04da623c91eb1326cf2511c,0x1ace23a6303c50af818a03df4abbbb480310280f14fa54440da1d936d8d4900d6b11c568c1ac601c881020d5f03df5a82215f10c8e410e4078ed0890d6b11da0,0xedaa2d503c748e923491c4d1efd49188b45c9238e8ad384a9c1ae603831689b24647481968792470491968580c4815710080a1640c57e3101e2206809b7c6bb4,0xf904f5aa3d5204a878e8848c97c1861c630df05d2e0b48c4e2e2d1f1389901e8750ad9856bc255e0d7b06bb80e2cefdbd16a3ab4d2ed2078e890d8f26b8d25bc,0x2b138d80f1d2b8d13550f2249aa07e411d056f011303c49da12ec65bcc39c1693bd03c750959835fc474c6342809f95496a4175104325f5bebac0f1daeb1696d,0x40eb9d2ba8abe10ac2350f43a6bc36187795e5a5e271f01e6e2b6e12b706c180e3d2fb78b2279d108d43c43a200d8f248e04fd6df92348291225bcc3ac5d362d,0xa034366de966260885aa8b7a40f762b7e12bf06cb80e5c52d4b4dc2b7612bb06c980e4c598e900a0261e62e9f169989c8c0825beb214a878ed758eca22fa1b7a,0xd8814a17aa4088c3ecaf96a7adc890c8e2108355f85ea8765f1310e8ed2468c3dc5a96340d274571c1b461011055bc3c74570c25860d9f01cd8330b51c244f20,0x8d0ffe6f0c40c22d5f139580fc8306e12cf06d990662680d0daf7b5c2d570e8ae584b1c1b56039f648c40821310208c3fc16a9bd031d4474c60be2620de1a1d1,0xe98d05b286f10ce9a03d6474146ff690a0de0620e116b189cbc07a4806df88e2ba60db701bed945f490faa5787e3f51d78ffe6f4849a55e07a42753af0486df8,0xdcf118b20a872a8de89cec88d4c87625b60dcb22cc4d1efd0df5c2d6b6474575c25a60dc701d384841bc518b226203c4502e80988582d677a07808c1d906dd88,0x8e15df096f8375c075e4210086f274320578741bc4915e3b23a634281aaa82ab6e505dd721caa0de2900dcf11d139f9d91ab80de47273b0811a7938a46c54900,0x876a4e9e4070ddf5b6b2a46469e238e8a24d55543d53793a58235f0379615e309718376c0766779126aeaa1fa9bc9d1cec8d6c37]) (by decide+kernel)
def stopd8_27:=stops 14 [0x33b1fc7dc7f7011fdbfc7f4c11fd29c7f2c31fc4747f0db1fd2fc7f3bf1fccfc7f3d71fc82c7f]
set_option maxHeartbeats 0 in
theorem stopl8_27:stopL8 stopd8_27:=stopg8 (stoph 344 4325 [0x1d8cb797a38275f279038ea23a63b7a102423d808e96f45e8609d6c993ab88dac37a652fba0af7857adec0eecadf942b3f4d3b0bd0c934236321d401bce491fb,0x1bd63ff1055afa9193b588d8c47141fd893b3815f37b03bf1663a0284dacac43514088bd2c13b182d45bc509827d1aea8874401bce491c140b5752df9109a722,0x106c6a4495896a22de913b99d91c1924037cc4712f301e3b221b1a8c4f52de47276f046ee495bb49ac37cc98d36f489dbc88dfc46f6437b64ec15fb0977837bc,0xe588c9e3c091d2264f164a2383b49193c389e0c8536eaa464ef6237711d01c37ec2240dbd445bc148af8c4b793bb9020eed097b88e98c2de226e2a83d22abac1,0x117d409e5c37be034070e030a48c44f26491c7457fc25f60dff01]) (by decide+kernel)
def stop_d_8:=((((stopd8_0++(stopd8_1++stopd8_2))++((stopd8_3++stopd8_4)++(stopd8_5++stopd8_6)))++((stopd8_7++(stopd8_8++stopd8_9))++((stopd8_10++stopd8_11)++(stopd8_12++stopd8_13))))++(((stopd8_14++(stopd8_15++stopd8_16))++((stopd8_17++stopd8_18)++(stopd8_19++stopd8_20)))++((stopd8_21++(stopd8_22++stopd8_23))++((stopd8_24++stopd8_25)++(stopd8_26++stopd8_27)))))
theorem stop_l_8:stopL8 stop_d_8:=(LA (LA (LA (LA stopl8_0 (LA stopl8_1 stopl8_2)) (LA (LA stopl8_3 stopl8_4) (LA stopl8_5 stopl8_6))) (LA (LA stopl8_7 (LA stopl8_8 stopl8_9)) (LA (LA stopl8_10 stopl8_11) (LA stopl8_12 stopl8_13)))) (LA (LA (LA stopl8_14 (LA stopl8_15 stopl8_16)) (LA (LA stopl8_17 stopl8_18) (LA stopl8_19 stopl8_20))) (LA (LA stopl8_21 (LA stopl8_22 stopl8_23)) (LA (LA stopl8_24 stopl8_25) (LA stopl8_26 stopl8_27)))))
def stop_x_8:=toC256 stop_d_8
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_8:1094=stop_d_8.length:=by decide+kernel
abbrev stopL9:=LevelN true stop_T 9
theorem stopg9 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 8 105 105 1094 0x7fffffff 0x80000000 (ofL [0x80000001,0x200000004,0x800000010,0x2000000040,0x8000000100,0x20000000400,0x80000001000,0x200000004000,0x800000010000,0x2000000040000,0x8000000100000,0x20000000400000,0x80000001000000,0x200000004000000,0x800000010000000,0x40000000,0x100000002]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_8 Wp hs=true):stopL9 Wp:=levelStep_fast (nl:=1094) (nx:=stop_x_8) hs stop_cfg stop_l_8 stop_n_8 rfl h
def stopd9_0:=stops 40 [0x7f083fda1ffa0fe707f0e91fd00fe5123f8588fe11a3f881bc40fe1323f801bc00fe38e3f861fc6b47ff43fcc1ff90fe1ee3fac1fc83c7f243f8a1fc10ff007f,0x4a1fc2847f2c3f8998fe12e3fd61fc2a47f9c3fb41fc35c7f303fd41fc32c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_0:stopL9 stopd9_0:=stopg9 (stoph 1822 108 [0x75d75d75d75d75d7595dbd26faebacaeb0faebaeb775d75d75d75d75d75d75d75d75816a0a25d680b1ebaebaebaebaebaebaebaebae3486f2de2526b03c775c7,0xd75d75d75d7595d75d75b92923524ab1d248ade937856568ac03eb0acaddc71d99483a9095aebaebaebaebaebaebaebaebaebaebaeb0de5bc4aaeb121e3bae3d,0xd607a6b8e904a4d62b25bc37826b124487d75d7329226b2baeb9452b2a56092e892baf23b6c531eb1f2265f489d7a414749bc4dbd3581eeeb8f5d75d75d75d75,0x3a6baebaebaebaebaebaeb2baeb03d0ba86f2de244d63b4d71c122448912932f894275f916c29fb58e6f2de903eb2257690489acb31226baeb1d010de5bc4bb4,0xedf59bebaeb131d3c4a9adda6b47aa9acc0aa43c5f420bc3ad5eabd78a39bcb78955878ed35d71c5e5bc37a440911de45589ac6b0304aac4850f0cc526ea95d6,0x2b2bc8c4b88a3b31ea7e5538ab13562eb1c5f12afa44abd20a39bcb7d607bbae3d75d75d75d75d75d75d7595d75d75d75e40fc0525aa65d507aab5556ea292ba,0xaebaebaebaebaebad795a9581709492a98553dea965568ab7356eeb1d09b786fac48949112bac4e1281e26b2b135d619b52baeb2baeb452ab9544d6569a6baeb,0xb405fe5202b582fac4a4d6245292afe4e85ea5414b5578970abf958e6f2de903eb2657792bac2baebac4ebaeb076f4543796f4d6078ed35c7aebaebaebaebaeb,0x882aeb1d137dbc5e50216a5a54e3a893ad7d63bac72b1226bac489aeb0d35d61a350de2526b03c4bbaeb8f5d75d75d75d759596b539ea0a65580ac1958f5d75b,0x7589135d6935d60a496d949fa99d50fca9fb50d55aac5565aae4d655ac7156078ed359bede9b78be84050d6afd63b2f85bc4a4d6078ed35c74820789491da455,0x5173148ea97753aea918aa7d553eab8d6b25caa8e91d76f1d622acdd5a82a0932f884ebe34893789b7a40f484ca412965510fa8ad1521cacd158c8e97624ac4d,0xa8755a6abd559ca82ee50ad3958d64b786f0495a2b00f4d68caebb04c3f52b8f1a4129358ac96f0de09aeb2b4913587d75d79122420b245489aebac48a5870aa,0xab57d63ba89ae3c6092b12244d96522cbe4054f1a8a7575ed3d4876b2dd6a7adb553796f481e48a474bb48244d6398928135a48aca11ca75292352e6a735516a,0xaebacc2f4b4879c2d32a4aac49b7d66f0acac2bacacf94aeb765a2e82f929115296a5cd4cda9f354aaa9a5555aaad563aa1ed7d5c0aba757c2aff5625acc75ab,0xfa86b765633796f12563bac4c7ac3c5e5bc37a440911de4558a8a7caa3979172066c5500aa595576a92470f816b115657ad2b5b82b8ad6baebaebaebaebaeb2b,0x2b5cd703ae095ceaa576f49bd35d75932c62c72a7d1535bb487a6dfaa6b8e912922f81e9d7862f15e9121e6bfe96305e19c7542ea9bd568aabd94a8c2358baba,0xd4b5eb90d63491eb775d75d75d75d75d75d75d660b40b44b80baca4ad49ea9655302a68d4e0a9f75446a91d54fab015632ad654607ac3158a6b235656acf759f,0x242a5d551ad5396a7b5504ad6621551d299d4686a9b9b57e6b03d628ac9759a2aee9dadb55c92bae545e92afa4a40557c61bcb7a40f4868543faacf5472aa312,0xace55a3eaef01ae9758d2456f49bd284a5601e9246a059d556ec4da152b8e9a136f0de9c88b94f14aebac4bc281e57589135d615f52baeb1290b4857a5945d25,0x95108aabe9b55d6a901555f2ed4b4eb87d759af2553796f481e40a474bbc95d62aebacad244854482ee28237aa7d5509aa3554a2aad54722a9be95882b17564f,0x24489aeb55a82dd94ba5bc50ca4a98553d6b18ab03c4bbacb7a562ab65580ab515756af4d605a87305675ad095a86b59d712aeb958c8e9378bd225278b2b1513,0xbeabd7557e1baced51d97f28aee558c5581e3b486f23a6de9040fac491da5237c969016217314ada829247b7acb5636adad5e2ac2559b6a3b72571faed35e8ea,0x9b7539aa87551aa8ba558aab395712af8d607ac4350e7cad275a8ab5fd6d1ade95cbabbc57b3a8935890f1da4b791d26f17c536f15f98537148c156f5baacb55,0xe5770af83517c0f126f136f4985894a7f294150c6a98f5ac4d6a2c7573aa4575543548e9777ed737aed75ef2a565626bac4b16212af2d22da2f32f4285dd4bca,0xbc4b786fac4a40852c5de41825c852b13aea23d577206c255acaba75806a92470f1dc0ab9]) (by decide+kernel)
def stopd9_1:=stops 22 [0x3d47f09d1fc57c7f0851ff40fe1223fa21fc3547f1311fde0fe2463fde1fdc0ffe07f203f8648ffb87f0811fc2ac7f883f8538ffd87f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_1:stopL9 stopd9_1:=stopg9 (stoph 913 1092 [0xc55deac1b58f6b4c5474c3aba4577caf9b5592de1bc2b1d81e911da89485d522d3aa4a8eee4140a0d1a8a4b540bc376aa09855744aef15f26a6f2de07d6474bb,0x235d2ebbfd7d0a8bd21bcb7a40f0f146e59a5091a86bd6b147a8bad60da91ed5531523a5de1b5d1ebbdd7ccaa041e3b3856a5965dc523ea6ad4147aaeb5642ad,0xa1bd5150acbebf5616a923575f50d4c5eba8d785afad549bc4dbd207d6474bb3796f131607a43e51c150eaa455092a86c5452aa978a91edbac215240a94dd5de,0x5a959bdeca925d554d523a5de375d56bc4d7daa8bc54550ca13b5471d4556aeb07586ea497557d4d531caead5e2abedd4de5bd207d6474bb0ac4a51f16a94262,0xb23a5da72081f588a37a778593295ae2abe520aa5054e6aa1d5140a8a491d58adbda5ab9b57bab0e564dad515b1aa5e55771eaeb15e32beed6b892078827ea8e,0xa89e5532231954367576eafdd62aa92d543ad6a3b95d765af335faaaeeb03cb7d64749beb882a2a8eeaa91513ef5256aebeb1adf75327aec35e56bf356de903e,0xb97d769af3b5fbaa905e0786f2de91f94b2524aa15f5366a1e953d6b58b45465eb15d496eaab6a91d2ef2baecb5e66bf5541148be208442844a4546c291f50ac,0x5b06b78d705a99b5770af495fd6ab25bc3781e0cca91da4346a2522f548a42a92a3a65bc437a14b1024476086b42624beaa254043491d3a5522eaa607dd55bfa,0xce6bb9d7a7aff15c828142035142be1c73504ceabba57a8aff353796f03eb23a5dd69078ed29571641711789426ea17153f6a9ad54aaae7568aaecd48d6a9ccd,0xe3a93591ede35750dc9abe35836b1cd40f1dcf6bbbd7abaff9541e20a4b788769081a93752fea2075ac4eaaa7d41c6abdd582ab1b566baab1aa4749bef5ae135,0x80a1246a55d44d0a9f9544aa89d4142ec5600ac395922aafcfd5b66a3b2fe995e1abdd5408dc2486f1da6b23a6de9ac1042923b3c50aeba851216a4fd441ea1,0x82a96ed5de9f5e26bded408fc080b828be97d2892b52bea22a95567a8b5551772b025620ac99557ac3ab91575fa8578aaf7d5023b1bc123b4d64748781f6f17d,0xbcb57caa8123ade903eb23a5d86f040f12250ecac44cdaaa3951d4923dbdfda928553a1eb71547754af1d5f0aa0486ae2485481f58ab0d5a8a2f50df26548e92,0x211312bb28be90a04396a927aacb55eaa85415525caa652750eeeae435cd6a3b0579aaf9d5024b16f481e3b4d64749beb88386a923a8a58a947d55f7554d72]) (by decide+kernel)
def stop_d_9:=(stopd9_0++stopd9_1)
theorem stop_l_9:stopL9 stop_d_9:=(LA stopl9_0 stopl9_1)
def stop_x_9:=toC256 stop_d_9
set_option maxHeartbeats 0 in
theorem stop_n_9:62=stop_d_9.length:=by decide+kernel
def stop_d_10:=stops 1 [63]
set_option maxHeartbeats 0 in
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nl:=62) (nx:=stop_x_9) (stoph 31 108 [0x2baebaebaebaebaebaebaebaebaebaebaebaebaebaebaeb]) stop_cfg stop_l_9 stop_n_9 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 2517080075593086192
def wit : Circuit := ⟨[⟨.or,[0,1]⟩,⟨.or,[3,5]⟩,⟨.not,[6]⟩,⟨.and,[3,1]⟩,⟨.or,[8,9]⟩,⟨.or,[4,0]⟩,⟨.and,[7,10]⟩,⟨.or,[9,5]⟩,⟨.and,[6,13]⟩,⟨.and,[11,12]⟩,⟨.not,[15]⟩,⟨.or,[14,2]⟩,⟨.and,[17,16]⟩],18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 4) (p1 := 28) (p2 := 29) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_129472__k13

theorem PEqualNP.Outside.V_meta_129472__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2517080075593086192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2517080075593086192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129472__k13.upper, PEqualNP.Outside.V_meta_129472__k13.lower⟩
