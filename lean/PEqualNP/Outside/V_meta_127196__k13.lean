import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127196__k13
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
def q8e (vs:LN) (w vi vj:Nat) (ng:B) (r:Nat):Nat:=let q:=q8 vs w r;Nat.lor q (if q.testBit vi^^ng then Nat.pow 2 vj else 0)
def r3e (u:B) (R:LN) (T:Nat) (R':LN) (G d:Nat) (vs:LN) (w vi vj:Nat) (ng fl:B):B:=
 (!fl||u)&&Nat.blt w 64&&Nat.blt vj 6&& !(vs.contains vj)&& !(m6 w vj)&&R.all (Nat.blt · 6)&&vs.all (fun v=>R.contains v&& !(m6 w v))&&q6 vs&&(range vs.length).all (fun j=>Nat.blt j 6&&R'.contains j)&&(range 64).all (fun r=>let q:=q8e vs w vi vj ng r;m6 d q&&((m6 T q^^fl)==m6 G r))
theorem mkSliceEq {u R T E R' E' G d L vs w vi vj ng fl} (_ :baseOK T R E=true) (hB':baseOK G R' E'=true) (hL:LowN u R' G L) (h:r3e u R T R' G d vs w vi vj ng fl=true):SliceProp u R T (d,L,vs,fl):=fun hu=>by
 have b':=o3 hB'
 simp only [r3e,m7,ba,ae,mem_range,bo,bq,bn,bl,cm,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,w6⟩,vj6⟩,vjn⟩,wjv⟩,R6⟩,hvs⟩,hnd⟩,hR'⟩,hr⟩:=h
 have ndv:vs.Nodup:=by clear hvs hR' hr vjn;induction vs with | nil=>exact .nil | cons _ _ ih=>simp only [q6,ba,bn,cm,decide_eq_false_iff_not] at hnd;exact nc.mpr ⟨hnd.1,ih hnd.2⟩
 have r0:∀ (vs:LN) w r,w<64->(∀ v ∈ vs,v<6)->q8 vs w r<64:=fun vs=>by
  induction vs with | nil=>exact fun _ _ hw _=>hw | cons v vs ih=>intro w r hw hv;exact ih _ _ (by change Nat.lor w _<2^6;refine Nat.or_lt_two_pow hw ?_;split;exact Nat.pow_lt_pow_right (by decide) (hv v (.head _));decide) fun x hx=>hv x (.tail _ hx)
 have r0e:∀ r,q8e vs w vi vj ng r<64:=fun r=>by unfold q8e;change Nat.lor _ _<2^6;exact Nat.or_lt_two_pow (r0 vs w r w6 fun v hv=>R6 v (hvs v hv).1) (by split;exact Nat.pow_lt_pow_right (by decide) vj6;decide)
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
 let f:a4->a4:=fun r=>⟨q8e vs w vi vj ng r.val,r0e r.val⟩
 have hne:∀ r i,i≠vj->(q8e vs w vi vj ng r).testBit i=(q8 vs w r).testBit i:=fun r i hi=>by unfold q8e;rw [n3,q9,decide_eq_false hi,baf,bof]
 have hvjn:vj ∉ vs:=decide_eq_false_iff_not.mp vjn
 have heq:∀ r,(q8e vs w vi vj ng r).testBit vj=((q8 vs w r).testBit vi^^ng):=fun r=>by unfold q8e;rw [n3,r1 vs w r vj hvjn,wjv,bfo,q9,decide_eq_true rfl,bat]
 have hav:∀ a ∈ o1 R,g2 ((o1 R').map h8) (q3 f (h8 a)):=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;have i6:=R6 i hi
  by_cases ivj:i=vj
  · subst ivj
    by_cases ivi:vi ∈ vs
    · obtain ⟨j,hj,rfl⟩:=mem_iff_getElem.mp ivi;obtain ⟨j6,jR⟩:=hR' j hj
      have hb:∀ r:a4,c1 (f r) (m4 (m9 i))=(c1 r (m4 (m9 j))^^ng):=fun r=>by rw [n1,n1,o5 ⟨i,i6⟩ (f r),o5 ⟨j,j6⟩ r];exact (heq r.val).trans (by rw [r2 vs w r.val j hj ndv fun x hx=>(hvs x hx).2])
      cases ng
      · rw [show q3 f (h8 (m4 (m9 i)))=h8 (m4 (m9 j)) from funext fun r=>by change c1 (f r) _ =c1 r _;simpa only [Bool.xor_false] using hb r];exact .inl (m3m (m3m jR))
      · rw [show q3 f (h8 (m4 (m9 i)))=f6 (h8 (m4 (m9 j))) from funext fun r=>by change c1 (f r) _ = !(c1 r _);simpa only [Bool.xor_true] using hb r];exact h1 (.inl (m3m (m3m jR)))
    · exact .inr (.inl ⟨w.testBit vi^^ng,funext fun r=>by change c1 (f r) _ =_;rw [n1,o5 ⟨i,i6⟩ (f r),heq r.val,r1 vs w r.val vi ivi]⟩)
  · by_cases iv:i ∈ vs
    · obtain ⟨j,hj,rfl⟩:=mem_iff_getElem.mp iv;obtain ⟨j6,jR⟩:=hR' j hj
      rw [show q3 f (h8 (m4 (m9 vs[j])))=h8 (m4 (m9 j)) from funext fun r=>by change c1 (f r) _ =c1 r _;rw [n1,n1,o5 ⟨vs[j],i6⟩ (f r),o5 ⟨j,j6⟩ r,hne r.val vs[j] ivj];exact r2 vs w r.val j hj ndv fun x hx=>(hvs x hx).2]
      exact .inl (m3m (m3m jR))
    · exact .inr (.inl ⟨w.testBit i,funext fun r=>by change c1 (f r) _ =_;rw [n1,o5 ⟨i,i6⟩ (f r),hne r.val i ivj];exact r1 vs w r.val i iv⟩)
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
  let mz:=Nat.land z d;let cz:=Nat.beq mz 0||Nat.beq mz d
  let gz:=cz||u1 d P mz
  let ma:=Nat.land a d;let ca:=Nat.beq ma 0||Nat.beq ma d
  if (u|| !gz)&& !(ca||u1 d P ma) then false else
  let mb:=Nat.land b d;let cb:=Nat.beq mb 0||Nat.beq mb d
  if (v|| !gz)&& !(cb||u1 d P mb) then false else
  match u2 d P r 0 with
  | none=>false
  | some s0=>
   let s:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif u&&ca then 1 else 0) (bif v&&cb then 1 else 0)))
   if gz then Nat.blt (Nat.add k cp) (Nat.add cL s)
   else Nat.blt (Nat.add (Nat.add k cp) 1) (Nat.add cL s)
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
 obtain ⟨hka',h⟩:=hk (u|| !(u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d))) _ _ h
 obtain ⟨hkb',h⟩:=hk (v|| !(u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d))) _ _ h
 have hka:u=true->(u3 d a||u1 d P (Nat.land a d))=true:=fun hu=>hka' (by rw [hu];rfl)
 have hkb:v=true->(u3 d b||u1 d P (Nat.land b d))=true:=fun hv=>hkb' (by rw [hv];rfl)
 cases hr0:u2 d P r 0 with | none=>rw [hr0] at h;cases h | some s0=>
  rw [hr0] at h;dsimp only at h;obtain ⟨h1,hs0⟩:=u5 r 0 s0 hr0;simp only [Nat.zero_add] at hs0
  have hs:s0+((bif u3 d (n0 o a b) then 1 else 0)+((bif u&&u3 d a then 1 else 0)+(bif v&&u3 d b then 1 else 0)))=r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0)):=by
   rw [<-hs0];unfold r5;cases u<;>cases v<;>simp only [bfa,bta,bcf,bct]<;>omega
  have key:∃ q b',g4 (rt.map h8) q b'/\t0 f b' P/\g2 b' (r9 f (n0 o a b))/\(∀ w,g2 bk w->g2 b' w)/\k+q<cL+(r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0))):=by
   cases hz:u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d)
   · have z':=hz;unfold u3 at z';simp only [z',bf,↓reduceIte,bl] at h
     have ha':(u3 d a||u1 d P (Nat.land a d))=true:=hka' (by rw [hz];simp only [bnf,Bool.or_true])
     have hb':(u3 d b||u1 d P (Nat.land b d))=true:=hkb' (by rw [hz];simp only [bnf,Bool.or_true])
     obtain ⟨n,n1,n2,n3,n4⟩:=t7 o a b hr hP (av hP ha') (av hP hb')
     exact ⟨_,n,n1,n2,n3,n4,by simp only [Nat.add_eq] at h;unfold u3 at hs;rwa [hs] at h⟩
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
abbrev Tabs:=L u0×LN×LN
def Tabs.cuts (t:Tabs):L u0:=t.1
def Tabs.mts (t:Tabs):LN:=t.2.1
def Tabs.xts (t:Tabs):LN:=t.2.2
abbrev q0:=Nat×Nat×Nat×L (L u0)×L (L (L LN))
abbrev ST:=Option u0×Option u0×Option u0×Option u0×LN
def k7o (k:Nat) (r:LN) (a b z:Nat) (u v:B):Option u0->B | none=>false | some ct=>k7b_2 k r a b z u v ct
def ab0nx (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,_,n0,_,nx):=c
 match aa82 nx (Nat.sub i n0) with | some s=>let kd:=p1 r a b z u v;Nat.beq kd.length s.length&&kd.all (p0 · s) | none=>false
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
     match aa8 c.2.2.2.1 i with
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
 let cs:=c.2.2.2.1;k7b_0l c (aa8 cs 0) (aa8 cs 1) (aa8 cs 2) (aa8 cs 3) T bm pn rm P Q Ws hs
def ab9 (u:B) (T k n0 bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (nx:L (L (L LN))) (Ws:L LN) (hs:LN):B:=
 u&&k7b_0 (am,k,n0,cs,nx) T bm pn rm P Q Ws hs
abbrev TabsP (u:B) (R:LN) (T:Nat) (t:Tabs):Prop:=
 u=true->(∀ c ∈ t.cuts,u9 R T c)/\t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true/\t.xts.all (fun n=>Nat.blt n 64&& !(T.testBit n))=true
def ac0 (T:Nat) (t:Tabs):B:=t.mts.all (fun p=>Nat.blt p 64&&m6 T p)&&t.xts.all (fun n=>Nat.blt n 64&& !(m6 T n))
theorem mkTabsP {u R T t} (hc:u=true->∀ c ∈ t.cuts,u9 R T c) (h:ac0 T t=true):TabsP u R T t:=fun hu=>by simp only [ac0,m7,ba] at h;exact ⟨hc hu,h.1,h.2⟩
abbrev q1 (t:Tabs) (k:Nat) (nx:L LN):q0:=(2^(t.mts.length*t.xts.length) - 1,k,t.cuts.length,toC16 t.cuts,toC256 nx)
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
theorem ad0nx {R T t k nx r a b o u v hi} (_ :TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:ab0nx (q1 t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 unfold ab0nx q1 at h;dsimp only at h
 cases hn1:aa82 (toC256 nx) (Nat.sub hi t.cuts.length) with
 | none=>rw [hn1] at h;cases h
 | some sn=>
  rw [hn1] at h;simp only [ba] at h;obtain ⟨hl,h0⟩:=h
  have ha:=ae.mp h0;rw [<-p2]
  exact m0 (a0 (p2 ..▸nk) (by simp only [length_map];exact be hl) fun w hw=>by obtain ⟨x,hx,rfl⟩:=mm.mp hw;obtain ⟨y,hy,he⟩:=an.mp ((p0_eq ..).symm.trans (ha x hx));exact mm.mpr ⟨y,hy,by rw [be he]⟩).symm (hn sn (aa92 hn1))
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
    · exact m0 pm (aa6 ht'.2.1 ht'.2.2 hm.1 km hm.2)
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
def ad7 (t:Tabs) (n0 bm pn rm am:Nat) (P Q:LN):B:=
 Nat.beq n0 t.cuts.length&&Nat.beq pn (Nat.pow 2 t.xts.length)&&Nat.beq bm (Nat.sub (Nat.pow 2 t.xts.length) 1)&&Nat.beq rm (z7 t.xts.length t.mts.length)&&Nat.beq am (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)&&(P==t.mts.map (Nat.pow 2))&&(Q==t.xts.map (Nat.pow 2))
def DagCfg (u:B) (R:LN) (T:Nat) (E:L N3) (t:Tabs) (n0 bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)):Prop:=
 baseOK T R E=true/\TabsP u R T t/\n0=t.cuts.length/\pn=Nat.pow 2 t.xts.length/\bm=Nat.sub (Nat.pow 2 t.xts.length) 1/\rm=z7 t.xts.length t.mts.length/\am=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1/\P=t.mts.map (Nat.pow 2)/\Q=t.xts.map (Nat.pow 2)/\cs=toC16 t.cuts
theorem mkDagCfg {u R T E t n0 bm pn rm am P Q} (hB:baseOK T R E=true) (ht:TabsP u R T t) (hc:ad7 t n0 bm pn rm am P Q=true):DagCfg u R T E t n0 bm pn rm am P Q (toC16 t.cuts):=by
 simp only [ad7,ba,bq] at hc;obtain ⟨⟨⟨⟨⟨⟨h0,hpn⟩,hbm⟩,hrm⟩,ham⟩,hP⟩,hQ⟩:=hc
 exact ⟨hB,ht,be h0,be hpn,be hbm,be hrm,be ham,hP,hQ,rfl⟩
theorem aa8_u9o {R T} {cs:L u0} (hc:∀ c ∈ cs,u9 R T c) (i:Nat):u9o R T (aa8 (toC16 cs) i):=by
 cases h:aa8 (toC16 cs) i with | none=>trivial | some ct=>exact hc ct (aa9 h)
theorem levelStep_fast {u R T E t k nt Wp n0 bm pn rm am P Q cs nx} (hs:LN) (hC:DagCfg u R T E t n0 bm pn rm am P Q cs) (hI:LevelN u T k nt) (hnx:nx=toC256 nt) (h:ab9 u T k n0 bm pn rm am P Q cs nx Wp hs=true):LevelN u T (k+1) Wp:=fun hu=>by
 subst hu;obtain ⟨hB,ht,e0,epn,ebm,erm,eam,eP,eQ,ecs⟩:=hC
 subst e0 epn ebm erm eam eP eQ ecs hnx;unfold ab9 k7b_0 at h;rw [bta] at h;dsimp only at h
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
def rf (s:BS):BS:=if 30≤s.2.1 then s else match s.2.2 with | []=>s | w::ws=>(s.1+(w<<<s.2.1),s.2.1+1024,ws)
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
 | 0,st,a=>(a,st)
 | n+1,st,a=>
  let s:=rf st
  if s.1%2=0 then rSt ws w n (adv s 7) (ad8 ws ((s.1>>>1)&&&63)::a)
  else rSt ws w n (adv s (w+1)) (ad8 ws ((s.1>>>1)&&&((1<<<w)-1))::a)
def mW:List Nat→Nat→List Nat | [],_=>[] | a::as,m=>if m%2=1 then a::mW as (m>>>1) else mW as (m>>>1)
def iW (v:Nat):List Nat→List Nat | []=>[v] | w::ws=>if Nat.ble v w then v::w::ws else w::iW v ws
def gW:List Nat→List Nat→List Nat | [],t=>t | v::vs,t=>iW v (gW vs t)
def rSs (rs:List Nat) (ws:List (List Nat)) (w nw:Nat):Nat→Nat→List Nat→BS→List (List Nat)
 | 0,_,_,_=>[]
 | n+1,pm,pn,st=>
  let s:=rf st
  let (rm,s1):=if s.1%2=0 then (pm,adv s 1) else ((s.1>>>1)&&&((1<<<nw)-1),adv s (nw+1))
  let s1:=rf s1;let kp:=mW pn s1.1;let s2:=rf (adv s1 pn.length)
  let (nn,s3):=if s2.1%2=0 then (1,adv s2 1) else if (s2.1>>>1)%2=0 then (2,adv s2 2) else if (s2.1>>>2)%2=0 then (0,adv s2 3) else ((s2.1>>>3)&&&15,adv s2 7)
  let p:=rSt ws w nn s3 kp
  gW (mW rs rm) (gW p.1 [])::rSs rs ws w nw n rm p.1 p.2
def states (rs:List Nat) (ws:List (List Nat)) (w n:Nat) (d:List Nat):List (List Nat):=rSs rs ws w rs.length n 0 [] (0,0,d)
def u8 (w:Nat):List Nat:=[w&&&0xffffffffffffffff,(w>>>64)&&&0xffffffffffffffff,(w>>>128)&&&0xffffffffffffffff,(w>>>192)&&&0xffffffffffffffff,(w>>>256)&&&0xffffffffffffffff,(w>>>320)&&&0xffffffffffffffff,(w>>>384)&&&0xffffffffffffffff,(w>>>448)&&&0xffffffffffffffff]
def gB:List Nat->List (List Nat) | a::b::r=>(u8 a++u8 b)::gB r | [a]=>[u8 a] | []=>[]
def uCg:Nat->Nat->List (Nat×Nat×Nat)×Nat
 | 0,w=>([],w)
 | n+1,w=>let (gs,w'):=uCg n (w>>>12);((w&&&3,(w>>>2)&&&31,(w>>>7)&&&31)::gs,w')
def uCc:Nat->Nat->List (Nat×List (Nat×Nat×Nat))
 | 0,_=>[]
 | n+1,w=>let (gs,w'):=uCg ((w>>>8)&&&7) (w>>>11);(w&&&255,gs)::uCc n w'
def uC (ws:List Nat):List (Nat×List (Nat×Nat×Nat)):=ws.flatMap fun w=>uCc (w&&&255) (w>>>8)
end Packed
open Packed
abbrev LA:=@LevelN_append
def g_bank:=gB [0xc0c0c0c0c0c0c0c030303030303030300c0c0c0c0c0c0c0cfafafafafafafafa50505050505050505454545454545454f0f00000f0f00000fcfcfcfcfcfcfcfc,0xfcfc0000fcfc0000ffccffccffccffccc8c8c8c8c8c8c8c8f300f300f300f3000000f0f00000f0f03300330033003300eeeeeeeeeeeeeeee4444444444444444,0x4040404040404043c3c3c3c3c3c3c3c00f000f000f000f0a8a8a8a8a8a8a8a8ff0cff0cff0cff0c32323232323232320f000f000f000f00f000f000f000f000,0xaeaeaeaeaeaeaeaedcdcdcdcdcdcdcdcf3f0f3f0f3f0f3f0cfcccfcccfcccfcccc00cc00cc00cc00fff0fff0fff0fff00e0e0e0e0e0e0e0efefefefefefefefe,0xfc00fc00fc00fc00fafa0000fafa000000cc00cc00cc00cc8c8c8c8c8c8c8c8cf4f4f4f4f4f4f4f4ffaaffaaffaaffaaeaeaeaeaeaeaeaeae0e0e0e0e0e0e0e0,0xf8f8f8f8f8f8f8f8eeee0000eeee0000fcfc0c0cfcfc0c0c030003000300030010101010101010108888888888888888f3f30000f3f300000000fcfc0000fcfc,0xc0ccccc0c0cccccfcccfcccfcccfccca0a0a0a0a0a0a0a05500550055005500fcfcccccfcfcccccfb00fb00fb00fb00fcf0fcf0fcf0fcf0babababababababa,0xef00ef00ef00ef00c0f0c0f0c0f0c0f000fc00fc00fc00fcffaa0000ffaa0000abaaabaaabaaabaac0ccc0ccc0ccc0cc33303330333033300f0c0f0c0f0c0f0c,0xa0a0a0a0a0a0a0a73007300730073000f0a0f0a0f0a0f0afff00000fff00000ffff0c0cffff0c0c0ccc0ccc0ccc0cccfffcfffcfffcfffc0000fafa0000fafa,0x3322332233223322b0b0b0b0b0b0b0b0bbaabbaabbaabbaa2222222222222222afaaafaaafaaafaa0000eeee0000eeeefa00fa00fa00fa00f0a0f0a0f0a0f0a0,0xee00ee00ee00ee00ccff0000ccff0000f3003300f30033000f0f00000f0f0000cf00cf00cf00cf003f003f003f003f00404040404040404030f030f030f030f0,0xf030f030f030f030ff88ff88ff88ff88eecceecceecceeccff330000ff330000f3f03300f3f03300ff04ff04ff04ff04faf0faf0faf0faf0f0ff0000f0ff0000,0xff000000ff000000ccfcccfcccfcccfc33cc33cc33cc33ccf0fcf0fcf0fcf0fcaf00af00af00af000c0cfcfc0c0cfcfc7070707070707070cc88cc88cc88cc88,0xaa00aa00aa00aabb00bb00bb00bb0000fa00fa00fa00fa0e0eeeee0e0eeeeeacacacacacacacacefccefccefccefccffff3300ffff330000ff000000ff0000,0xeeee0e0eeeee0e0eccc0ccc0ccc0ccc0fefe0000fefe0000ff10ff10ff10ff105554555455545554050005000500050000ee00ee00ee00eefaaafaaafaaafaaa,0xf0c0f0c0f0c0f0c0ff8cff8cff8cff8cff30ff30ff30ff30eeaaeeaaeeaaeeaa50f050f050f050f00ff00ff00ff00ff0fff00f00fff00f000050f0f00050f0f0,0xcacacacacacacacaffff0f00ffff0f00ffccccccffcccccc0f0e0f0e0f0e0f0eaa00aa00aa00aa0011001100110011001010f0f01010f0f0f4f40000f4f40000,0xfefcfefcfefcfefcab00ab00ab00ab0044cc44cc44cc44ccefef0000efef00003434343434343434fbfafbfafbfafbfaf2f2f2f2f2f2f2f2f0faf0faf0faf0fa,0x33323332333233326666666666666666aba8aba8aba8aba8ffc0ffc0ffc0ffc0030203020302030200f0f0f000f0f0f0cc0ccc0ccc0ccc0cfafaaaaafafaaaaa,0xd0d0d0d0d0d0d0d03333000033330000cccc0000cccc00005450545054505450fffc0000fffc0000f5f50000f5f50000ececececececececfbfb0000fbfb0000,0xff54ff54ff54ff545000500050005000fbf0fbf0fbf0fbf0544454445444544400cccccc00ccccccfc0cfc0cfc0cfc0c5a5a5a5a5a5a5a5af4f40404f4f40404,0x3f0c3f0c3f0c3f0cf0f03000f0f03000eeeecccceeeeccccff50ff50ff50ff500c000c000c000c00cecececececececefff0ff00fff0ff00fcf8fcf8fcf8fcf8,0xefeeefeeefeeefee3000300030003000fca8fca8fca8fca8f0f01010f0f0101073507350735073507700770077007700f8f80000f8f80000fffafffafffafffa,0xf050f050f050f0505555000055550000aaaa0000aaaa00000000ffaa0000ffaafefafefafefafefaaeaeeeeeaeaeeeeef1f10000f1f10000ff44ff44ff44ff44,0x98989898989898980cfc0cfc0cfc0cfcf3c0f3c0f3c0f3c00a0aaaaa0a0aaaaac4c4c4c4c4c4c4c4a2a2a2a2a2a2a2a2aafaaafaaafaaafa5150515051505150,0xfff0f0f0fff0f0f0ffeeffeeffeeffee0f00ff000f00ff000b0a0b0a0b0a0b0afcff0000fcff0000fe00fe00fe00fe001e1e1e1e1e1e1e1e3636363636363636,0xcfcfcccccfcfccccaaa8aaa8aaa8aaa8ffaa0f0affaa0f0afbaafbaafbaafbaaf3f00000f3f000007777000077770000ff0cffccff0cffcc3300f3f03300f3f0,0xaaeeaaeeaaeeaaee3030f0f03030f0f0fcfcf0f0fcfcf0f0cfcecfcecfcecfcefcecfcecfcecfcecf0e0f0e0f0e0f0e0f8f88888f8f88888cceecceecceeccee,0x232223222322232255445544554455447474747474747474eaea0000eaea0000cfc0cfc0cfc0cfc0040c040c040c040c0e0c0e0c0e0c0e0c5550555055505550,0xc8fac8fac8fac8faf3f2f3f2f3f2f3f203fc03fc03fc03fcfc30fc30fc30fc300100010001000100ccc8ccc8ccc8ccc80404444404044444a4a4a4a4a4a4a4a4,0xfefe0000fefeb8b8b8b8b8b8b8b85c5c5c5c5c5c5c5cfcfc8c8cfcfc8c8c00500050005000504400440044004400feeefeeefeeefeee0303000003030000,0xa8aaa8aaa8aaa8aaafa0afa0afa0afa00e0efefe0e0efefec3c0c3c0c3c0c3c00054005400540054540054005400540000c0f0f000c0f0f0fafa0a0afafa0a0a,0x4544454445444544ffff0404ffff0404fffc0300fffc0300f4f44444f4f44444e0e00000e0e00000feccfeccfeccfeccc0c8c0c8c0c8c0c83230323032303230,0xfafaf0f0fafaf0f0f3a2f3a2f3a2f3a2103010301030103030fc30fc30fc30fc3f303f303f303f30c000c000c000c000eafaeafaeafaeafa0e0a0e0a0e0a0e0a,0x33f033f033f033f0bcbcbcbcbcbcbcbccdcccdcccdcccdccfef0fef0fef0fef0bb88bb88bb88bb882a2a2a2a2a2a2a2a0000fff00000fff05050f0f05050f0f0,0xd8d8d8d8d8d8d8d84c4c4c4c4c4c4c4c000c000c000c000c02020202020202028a8a8a8a8a8a8a8a5454444454544444fcfefcfefcfefcfeaeeeaeeeaeeeaeee,0xc8c0c8c0c8c0c8c0ff0aff0aff0aff0acf8acf8acf8acf8a55ff000055ff0000faf00000faf00000ffff1010ffff10100eee0eee0eee0eeefcf00000fcf00000,0xc0e0c0e0c0e0c0e54fc54fc54fc54fcababaaaaababaaaabafabafabafabafaf1f0f1f0f1f0f1f070700000707000004444cccc4444ccccdcfcdcfcdcfcdcfc,0xffff0e0effff0e0e9c9c9c9c9c9c9c9cfcfc0404fcfc04040030003000300030ae0cae0cae0cae0cc0c0ccccc0c0cccc3222322232223222e0eee0eee0eee0ee,0x737300007373000000ccf0fc00ccf0fc0f040f040f040f0403f003f003f003f030323032303230323070307030703070fa0afa0afa0afa0a1414141414141414,0x3e3e3e3e3e3e3e3ec0c0f0f0c0c0f0f0f4fcf4fcf4fcf4fc0808080808080808ccffccccccffcccc0504050405040504ffa0ffa0ffa0ffa0e2e2e2e2e2e2e2e2,0xe0c0e0c0e0c0e0c0fffcfcfcfffcfcfc0fcc0fcc0fcc0fcceaeeeaeeeaeeeaeeffff0300ffff03003f3c3f3c3f3c3f3cccaaccaaccaaccaa40cc40cc40cc40cc,0xe0a0e0a0e0a0e0a0fefe0e0efefe0e0e10f010f010f010f0fffc0f0cfffc0f0cf0fc00ccf0fc00ccfb00bb00fb00bb00cc44cc44cc44cc448c0c8c0c8c0c8c0c,0xffae0c0cffae0c0cf100f100f100f100af8caf8caf8caf8c3310331033103310c888c888c888c88888aa88aa88aa88aaffaf0000ffaf0000f3f00300f3f00300,0xffff00ccffff00ccf3f3f0f0f3f3f0f032fa32fa32fa32faafafaaaaafafaaaa00440044004400442e2e2e2e2e2e2e2efaaa0000faaa0000f5f0f5f0f5f0f5f0,0xfefe0404fefe0404fcf00c00fcf00c00faff0000faff0000c8ccc8ccc8ccc8ccefaaefaaefaaefaa0000e0e00000e0e01c1c1c1c1c1c1c1cffab0000ffab0000,0x445444544454445404cc04cc04cc04ccee22ee22ee22ee224f444f444f444f44ffff0f0cffff0f0c0ffc0ffc0ffc0ffc3c0c3c0c3c0c3c0cba30ba30ba30ba30,0xaaeaaaeaaaeaaaeac0c4c0c4c0c4c0c43f2a3f2a3f2a3f2a0e0e0c0c0e0e0c0c3a3a3a3a3a3a3a3a5054505450545054ff22ff22ff22ff228c888c888c888c88,0x8ccc8ccc8ccc8cccdcccdcccdcccdccc0444044404440444ffff8c8cffff8c8c10501050105010500000f4f40000f4f43000f0f03000f0f0ffaaff00ffaaff00,0xf4f0f4f0f4f0f4f00000f3f00000f3f0fdfd0000fdfd000050f0000050f000002300230023002300fffc0c0cfffc0c0cfffa0000fffa0000f0f05050f0f05050,0xa0aaa0aaa0aaa0aaafaeafaeafaeafaefefeeeeefefeeeeef000f0f0f000f0f01110111011101110dc50dc50dc50dc50ff300000ff300000c0f00000c0f00000,0xf0c0c0c0f0c0c0ceeeeaaaaeeeeaaaa00c000c000c000c00cae0cae0cae0cae0c080c080c080c08eac0eac0eac0eac0cc00cccccc00cccc0505000005050000,0xffff0f0affff0f0afcacfcacfcacfcacaeaaaeaaaeaaaeaab0f0b0f0b0f0b0f040f040f040f040f000fe00fe00fe00fefe0efe0efe0efe0efb88fb88fb88fb88,0x3700370037003700f444f444f444f444f0f30000f0f3000054ff000054ff00000000fffc0000fffca0f0a0f0a0f0a0f0f0fa0000f0fa0000f0f50000f0f50000,0xbbbbaaaabbbbaaaab0a0b0a0b0a0b0a0fafefafefafefafe00fcfcfc00fcfcfceeaa0000eeaa0000eefeeefeeefeeefef0fff0f0f0fff0f0bf00bf00bf00bf00,0xff0fff00ff0fff00ff33ff00ff33ff00ffccff00ffccff00feaafeaafeaafeaaddccddccddccddccffaeffaeffaeffae510051005100510040c040c040c040c0,0xfefe0c0cfefe0c0cf5f00500f5f005000404f4f40404f4f4b4b4b4b4b4b4b4b4ee0eee0eee0eee0e11ee11ee11ee11eeefe0efe0efe0efe03330330033303300,0xf0a00000f0a00f0affaa0f0affaa0054fcfc0054fcfc08aa08aa08aa08aafb08fb08fb08fb08335033503350335005fa05fa05fa05facfcacfcacfcacfca,0xff30ff00ff30ff000c0f0c0c0c0f0c0c303c303c303c303cfffc3300fffc330056565656565656560f00fff00f00fff0bebebebebebebebee0e0c0c0e0e0c0c0,0xe4e4e4e4e4e4e4e4aafafafaaafafafabbbabbbabbbabbbaf3330000f3330000fffefffefffefffef0fef0fef0fef0fe44f444f444f444f40700070007000700,0xc4c0c4c0c4c0c4cc0d0c0d0c0d0c0d0cd00cd00cd00cd00ccfeccfeccfeccfe3020302030203020fac8fac8fac8fac85f005f005f005f00f400f400f400f400,0xff0c0c0cff0c0c0cffaaaaaaffaaaaaaaaffaaaaaaffaaaa5500ff005500ff00fefefcfcfefefcfc0000eaea0000eaea88cc88cc88cc88ccc0eac0eac0eac0ea,0x404fcfc0404fcfcfff0af00fff0af001010fefe1010fefeefee0f00efee0f00fe32fe32fe32fe32e0f0e0f0e0f0e0f0fbc8fbc8fbc8fbc85504550455045504,0xcfcfc000cfcfc0300f3f00300f3f0a8a8aaaaa8a8aaaac0e0c0e0c0e0c0e0f0a00000f0a00000faf0aa00faf0aa000404fefe0404fefefbfa3300fbfa3300,0x44ff000044ff0000f888f888f888f888f800f800f800f800cf00ff00cf00ff00ff08ff08ff08ff080c3c0c3c0c3c0c3c57545754575457543c303c303c303c30,0x50dc50dc50dc50dc50ff000050ff0000f0f4f0f4f0f4f0f4dd00dd00dd00dd005544444455444444babafafababafafaeee0eee0eee0eee0eeff0000eeff0000,0xdc00dc00dc00dc00f500f500f500f5000000ccfc0000ccfcfa32fa32fa32fa320000f0300000f0300000f0fc0000f0fcfefeccccfefecccc4044404440444044,0xea00ea00ea00eaea00ea00ea00ea000d0c0d0c0d0c0d0cfc54fc54fc54fc540c040c040c040c04b030b030b030b030afaf0000afaf00005050000050500000,0x303000003030000020202020202020205554545455545454faeafaeafaeafaea3300ff003300ff00fffcff00fffcff00eaaaeaaaeaaaeaaaaeae0c0caeae0c0c,0xfcfcdcdcfcfcdcdcfefe1010fefe10101010fcfc1010fcfcfbf8fbf8fbf8fbf8aba0aba0aba0aba05c5cdcdc5c5cdcdcfabafabafabafabacfcf0000cfcf0000,0x5454040454540404c4c44444c4c44444c2c2c2c2c2c2c2c2ccfc0c0cccfc0c0ccdcdcccccdcdccccfb003300fb003300f4f4fcfcf4f4fcfcf0f08080f0f08080,0xf8faf8faf8faf8faf30cf30cf30cf30cf700f700f700f7000000c0f00000c0f0fffc0f00fffc0f00c0ff0000c0ff0000fefc0000fefc0000cc8ccc8ccc8ccc8c,0xb000b000b000b00f2f20000f2f20000ff0eff0eff0eff0e0e000e000e000e001f001f001f001f00baaabaaabaaabaaaf330f330f330f330cfff0000cfff0000,0x320032003200320004000400040004000404cccc0404cccc00fafafa00fafafafffafafafffafafabbb0bbb0bbb0bbb0ccdcccdcccdcccdcf0b0f0b0f0b0f0b0,0xf0fc0000f0fc0000bfaabfaabfaabfaafcdcfcdcfcdcfcdcfcf4fcf4fcf4fcf455aa55aa55aa55aa4050405040504050f0303030f03030300000fcf00000fcf0,0xeeaeeeaeeeaeeeae22aa22aa22aa22aa00ae00ae00ae00aefff30000fff30000ae00ae00ae00ae00f0c0c0c0f0c0c0c00300ff000300ff00ffa8ffa8ffa8ffa8,0x404eeee0404eeeef380f380f380f380c8f8c8f8c8f8c8f8fbaabbaafbaabbaacbc8cbc8cbc8cbc8cffccffccffccffc03300330033003300aaa0aaa0aaa0aaa,0xffff1100ffff1100ffff0f0effff0f0effee1100ffee1100a888a888a888a8880f00efee0f00efee1e1efefe1e1efefeffee3300ffee33001010fafa1010fafa,0x3300fbfa3300fbfafafa0202fafa02020050fafa0050fafafff00500fff00500acac8c8cacac8c8c0404545404045454f4f45454f4f45454bbccbbccbbccbbcc,0xf8f80808f8f808083838383838383838ffff0500ffff0500fffa0500fffa0500fffa0f0afffa0f0afffa0f00fffa0f00fbfa0000fbfa0000a8a0a8a0a8a0a8a0,0xf080f080f080f080ceceeeeececeeeee1050f0f01050f0f07575000075750000c0f0c0c0c0f0c0c03fcc3fcc3fcc3fccc3c2c3c2c3c2c3c23e3c3e3c3e3c3e3c,0xf040f040f040f040ffeeeeeeffeeeeeedcdcfcfcdcdcfcfcfefef0f0fefef0f0f010f010f010f010ffee0000ffee00008f888f888f888f880f080f080f080f08,0xaaeeeeeeaaeeeeee0030303000303030ff303030ff303030eca0eca0eca0eca04f004f004f004f0000f400f400f400f4fff4fff4fff4fff4ffbb0000ffbb0000,0xff3f0000ff3f00007f007f007f007f00ecfcecfcecfcecfc3130313031303130f8fcf8fcf8fcf8fc0c8c0c8c0c8c0c8cccfcfcfcccfcfcfcf0fcfcfcf0fcfcfc,0xeaeafafaeaeafafaf000ff00f000ff00cc00ff00cc00ff00fefeaaaafefeaaaa57005700570057003fc03fc03fc03fc01500150015001500ffeaffeaffeaffea,0xeeaa0000eeaacf30cf30cf30cf3000ba00ba00ba00baba00ba00ba00ba00f0300000f0300000fbaa0000fbaa0000cf0ccf0ccf0ccf0cff0cff00ff0cff00,0xc0c00000c0c00001111000011110000fc00cc00fc00cc00eeeaeeeaeeeaeeea0000faaa0000faaafcf0cc00fcf0cc00c030c030c030c03030c030c030c030c0,0xfeee0000feee0000ffee0f0effee0f0eeeee0c0ceeee0c0c62626262626262626060606060606060fc3c0c0cfc3c0c0cfcac0c0cfcac0c0cff3cff3cff3cff3c,0xfbf00000fbf00000fecefecefecefece5858585858585858fafa0808fafa0808afccafccafccafccfbf0bb00fbf0bb002c2c2c2c2c2c2c2ceeee0e00eeee0e00,0x5404540454045404dcfc0000dcfc0000363c363c363c363cf4fc0000f4fc0000f1f30000f1f300001e3c1e3c1e3c1e3cfefe0a0afefe0a0afafa3200fafa3200,0x3000fcfc3000fcfc0300fff00300fff0eb00eb00eb00eb00ff14ff14ff14ff14e8e8e8e8e8e8e8e8eaea0a0aeaea0a0a0c0eccee0c0ecceeffaa3300ffaa3300,0xfcfc0c00fcfc0c00ffffab00ffffab000f0cfffc0f0cfffcfff00300fff003003c3c0c0c3c3c0c0cab54ab54ab54ab54fefe0202fefe02020c00fcfc0c00fcfc,0x70007000700070007370737073707370eeaa0e0aeeaa0e0aff300f00ff300f00fcfc0cccfcfc0cccfaf8faf8faf8faf8a6a6a6a6a6a6a6a6efee0000efee0000,0xf3e2f3e2f3e2f3e25e5e5e5e5e5e5e5ee0e0eeeee0e0eeeeefefeeeeefefeeeeb888b888b888b8888b888b888b888b8876767676767676766666000066660000,0x45454444454544442e222e222e222e228a888a888a888a88ffff0cccffff0ccce222e222e222e222000e000e000e000e100010001000100000eeeeee00eeeeee,0xfcb8fcb8fcb8fcb85010501050105010f222f222f222f2222f222f222f222f22f020f020f020f0200f020f020f020f02d4d4d4d4d4d4d4d44455444444554444,0xa3a0a3a0a3a0a3a0f3a0f3a0f3a0f3a0555050505550505020222022202220224f4f44444f4f4444dcdcccccdcdcccccecec0000ecec0000f4f4f0f0f4f4f0f0,0xca0aca0aca0aca0aff32ff32ff32ff32cc04cc04cc04cc04c800c800c800c8005510551055105510c8c8ccccc8c8ccccb3a0b3a0b3a0b3a0aca0aca0aca0aca0,0xcc40cc40cc40cc40ce0ace0ace0ace0a3b0a3b0a3b0a3b0a330233023302330230f0303030f03030fcf0fcfcfcf0fcfc3a0a3a0a3a0a3a0aa2a0a2a0a2a0a2a0,0xfdfcfdfcfdfcfdfc30ba30ba30ba30ba3010301030103010ccee0000ccee0000080a080a080a080a005050500050505000dc00dc00dc00dcffdcffdcffdcffdc,0x3cfc3cfc3cfc3cfc7f7f00007f7f0000ff80ff80ff80ff80f0a0f000f0a0f0000f0a0f000f0a0f0010103030101030305d0c5d0c5d0c5d0ca8fca8fca8fca8fc,0xf7f70000f7f70000fbfbfafafbfbfafaff03ff00ff03ff00aafeaafeaafeaafeff02ff02ff02ff02fc00fcfcfc00fcfcfcfffcfcfcfffcfcfc3cfc3cfc3cfc3c,0xf3fcf3fcf3fcf3fc030c030c030c030cf2faf2faf2faf2fa0e0aeeaa0e0aeeaa4500450045004500ffbaffbaffbaffbaaaaeaaaeaaaeaaaef300ff00f300ff00,0xfefefafafefefafabbbb0000bbbb00004444000044440000f0f03030f0f03030eceeeceeeceeeceeceeeceeeceeeceee0c00cc000c00cc00cc330000cc330000,0xfffc8c8cfffc8c8c9898f8f89898f8f80300330003003300abab0000abab000054540000545400003f3f00003f3f0000c0c00000c0c000008080808080808080,0xefefe000efefefefe1e1efefe1e1efcfc1010fcfc1010eeee0202eeee0202b8f8b8f8b8f8b8f87474000074740000ab00fbf0ab00fbf0c9c8c9c8c9c8c9c8,0xc0c8c8c0c0c8c8c0c0cdcdc0c0cdcdcfff40404fff40404ffeeff0effeeff0eee000e00ee000e001100f1f01100f1f00f0eefee0f0eefee1000f0f01000f0f0,0xfefa0e0afefa0e0a0e0afefa0e0afefaff320000ff3200000c0cfefe0c0cfefeaea0aea0aea0aea0fac8c8c8fac8c8c8ffc8c8c8ffc8c8c8c8ff0000c8ff0000,0xfbfabbaafbfabbaab8a8b8a8b8a8b8a85353505053535050afacafacafacafacff230000ff2300005a5afafa5a5afafa51501100515011000b0afbfa0b0afbfa,0x302ffaa0302ffaafefcaa00fefcaa00be3cbe3cbe3cbe3c143c143c143c143c73f3000073f30000fbf30000fbf30000343c343c343c343c1c3c1c3c1c3c1c3c,0xcac0cac0cac0cac3010f0f03010f0f0fcec0000fcec00003350f3f03350f3f0fcf80c08fcf80c08ffaa0c08ffaa0c08fcfd0000fcfd0000ffaa0302ffaa0302,0xf2f2fafaf2f2fafaf2f20202f2f202025514551455145514aa28aa28aa28aa28c3c3c0c0c3c3c0c03f00fff03f00fff05414541454145414acac0c0cacac0c0c,0x33fc33fc33fc33fcfcfc3000fcfc3000fb00ab00fb00ab00ff04ff54ff04ff540300fffc0300fffc0f00fffc0f00fffc3300fffc3300fffc00ccfcfc00ccfcfc,0xf0fc000cf0fc000cfcff0c0cfcff0c0cfff00c00fff00c00ccff0c0cccff0c0cf4f50000f4f50000fffe0000fffe0000fffcff0cfffcff0cfc000c00fc000c00,0xff333300ff33330033c0f3f033c0f3f033ccf3fc33ccf3fcf3fc33ccf3fc33ccf0f01050f0f01050f3f30300f3f303000b0afbaa0b0afbaaf2f0f2f0f2f0f2f0,0x9090909090909090cf88cf88cf88cf88fc88fc88fc88fc883f083f083f083f08fc70fc70fc70fc7030f830f830f830f800f0c0f000f0c0f033f0330033f03300,0xffe0ffe0ffe0ffe010dc10dc10dc10dce000e000e000e0000cee0cee0cee0cee0044eeee0044eeee1a1a1a1a1a1a1a1a26262626262626269988998899889988,0xbfb0bfb0bfb0bfb0bf8cbf8cbf8cbf8cf322f322f322f322000eeeee000eeeeef1f01100f1f011000000f0e00000f0e0e0e0f0f0e0e0f0f0f1f1f0f0f1f1f0f0,0x4404440444044404b0b0f0f0b0b0f0f0545450505454505010105050101050503344334433443344bb44bb44bb44bb444a4a4a4a4a4a4a4a04f404f404f404f4,0xa5a0a5a0a5a0a5a0848484848484848448484848484848483320332033203320efecefecefecefec5055505050555050dcdc5050dcdc50508c8ccccc8c8ccccc,0x320232023202320237303730373037303530353035303530cafacafacafacafaffc8ffc8ffc8ffc804fc04fc04fc04fc23202320232023205350535053505350,0x8cfc8cfc8cfc8cfc8c008c008c008c00fb0afb0afb0afb0acc08cc08cc08cc08333030303330303000c8fafa00c8fafafefa0000fefa00000032003200320032,0xff000f00ff000f00ff505050ff5050505040504050405040bf30bf30bf30bf30f350f350f350f350acfcacfcacfcacfcaf50af50af50af508c8cfcfc8c8cfcfc,0xff2aff2aff2aff2a55405540554055406a6a6a6a6a6a6a6aeaeac0c0eaeac0c0c4c0c4c0c4c0c4c07030703070307030f200f200f200f200d0c0d0c0d0c0d0c0,0xffc0c0c0ffc0c0c0c300c300c300c300003c003c003c003c3c003c003c003c0082828282828282822828282828282828aa2aaa2aaa2aaa2a33c033c033c033c0,0x4540454045404545410541054105410ab88ab88ab88ab8810541054105410540202aaaa0202aaaafd00fd00fd00fd00aaeaeaeaaaeaeaea3f303f003f303f00,0xaeaefefeaeaefefe5151505051515050fc00ff00fc00ff003030fcfc3030fcfcfbfbf0f0fbfbf0f0efefccccefefcccc0054545400545454ff545454ff545454,0xaeaeaaaaaeaeaaaa000cf0fc000cf0fc0cff0c0c0cff0c0cffa2ffa2ffa2ffa2ffae0000ffae0000aa08aa08aa08aa08f3ff0000f3ff0000fefeaeaefefeaeae,0x20a020a020a020ad050d050d050d050cfc0cf00cfc0cf00ff8aff8aff8aff8a9a9a9a9a9a9a9a9afff30f00fff30f00f3f0f300f3f0f300a200a200a200a200,0xcc00cc00cc00cc00222022202220222c444c444c444c444f030f000f030f00070507050705070501144114411441144bbeebbeebbeebbeeffff33ccffff33cc,0x4c444c444c444c443330030033300300000cc0cc000cc0ccfffccfccfffccfccccc00c00ccc00c00fc0cfcccfc0cfccc0cfc0ccc0cfc0cccc00cc00cc00cc00c,0x30b030b030b030b0c080c080c080c080c8c8fafac8c8fafa3232fafa3232fafaff444444ff444444ff40ff40ff40ff408f008f008f008f00eaee0000eaee0000,0xcc0c0c0ccc0c0c0ceaeaeeeeeaeaeeeeccc0cc00ccc0cc00000c0c0c000c0c0c5454fcfc5454fcfc8c8c0c0c8c8c0c0cb0b03030b0b0303004040c0c04040c0c,0x676667666766676667670000676700006700670067006700ff98ff98ff98ff9806066666060666669090f0f09090f0f06f006f006f006f00abccefccabccefcc,0x1c1cfcfc1c1cfcfce300e300e300e300eeae0e0eeeae0e0effae0e0effae0e0e0054fefe0054fefe1a1afafa1a1afafa98d898d898d898d82424242424242424,0xf0fc10dcf0fc10dcee2e0e0eee2e0e0e3e0e3e0e3e0e3e0ef310f310f310f310ef0cef0cef0cef0cefee0300efee0300e3e0e3e0e3e0e3e0fcfc1c1cfcfc1c1c,0xefe00f00efe00f00ffe01f00ffe01f001e0e1e0e1e0e1e0ee1e0e1e0e1e0e1e0e1e10000e1e10000ffff1e1effff1e1e3310f3f03310f3f01110f3f01110f3f0,0xfff10e00fff10e00f10ef10ef10ef10efffe0100fffe010001fe01fe01fe01fe3e323e323e323e32efee0100efee010001ee01ee01ee01ee0f00efe00f00efe0,0x6466646664666466eefe0e0eeefe0e0e000ee0ee000ee0eeeee00e00eee00e00feee0e0efeee0e0e4444e4e44444e4e41110f1f01110f1f0fffe0e0efffe0e0e,0xa4e4a4e4a4e4a4e4ffae0404ffae0404fff40b00fff40b000bf40bf40bf40bf40054f4f40054f4f4f0e0f000f0e0f000554455045544550410f0f0f010f0f0f0,0xfefa0c00fefa0c00cbcbc8c8cbcbc8c83734373437343734fbfa0300fbfa03005b5a5b5a5b5a5b5a7b007b007b007b0044f4040444f40404a4a40404a4a40404,0xfefa0400fefa0400f4f00400f4f00400fbfa0100fbfa010001fa01fa01fa01faf1f00100f1f001003632363236323632cbcacbcacbcacbca00cafafa00cafafa,0xfbfa0b0afbfa0b0afafa3a0afafa3a0a3a0afafa3a0afafaf3f00100f3f00100585a585a585a585afcf00400fcf00400cd32cd32cd32cd32fffe0404fffe0404,0xd4d45454d4d45454f3f02300f3f0230023502350235023506300630063006300ff9cff9cff9cff9cccfe0404ccfe0404ccfe0c0eccfe0c0eccfc0404ccfc0404,0xffae8c8cffae8c8c8484040484840404f3007300f3007300fcf08c00fcf08c00ef8cef8cef8cef8c731073107310731023dc23dc23dc23dcf3002300f3002300,0x54a854a854a854a89c3c9c3c9c3c9c3cb43cb43cb43cb43c53007300530073004848c8c84848c8c83350735033507350bcacbcacbcacbcacffff3350ffff3350,0xfffe0302fffe03020302f3f20302f3f20302f3a20302f3a2fca80c08fca80c08f3f20302f3f20302f3a20302f3a203023c2c3c2c3c2c3c2c3c383c383c383c38,0xc3c6c3c6c3c6c3c6fcec0c4cfcec0c4cc3d2c3d2c3d2c3d2f3a03300f3a03300f0a03000f0a030000050c0f00050c0f00050f3f00050f3f00c0cfcac0c0cfcac,0xa9a8a9a8a9a8a9a83c363c363c363c363c343c343c343c343c1e3c1e3c1e3c1e3300f3003300f300aaeeeaeeaaeeeaeef0e0c0c0f0e0c0c0fcfd0c08fcfd0c08,0xebeb0000ebeb0000c0330000c0330000ffea1500ffea150015ea15ea15ea15eafcfc1414fcfc1414ffea3f00ffea3f001e1e3c3c1e1e3c3cfdfc0100fdfc0100,0xab00fffcab00fffcfffcab00fffcab00fffe0300fffe0300c300ff00c300ff00ff3cff00ff3cff00ff3c0000ff3c0000c3ff0000c3ff00007d7d00007d7d0000,0xff10ff54ff10ff54fbf0ab00fbf0ab000000fbf00000fbf00054f0f40054f0f4f0f40054f0f400543354335433543354abccabccabccabcc0c0c04040c0c0404,0xaba8abaaaba8abaa55545504555455040e0afeaa0e0afeaafcfc3c0cfcfc3c0c3c0cfcfc3c0cfcfcfc300c00fc300c00040f0404040f0404ef00ab00ef00ab00,0xfffc0fccfffc0fcc30c0f0f030c0f0f0f0f030c0f0f030c0565a565a565a565a1e5a1e5a1e5a1e5a45ba45ba45ba45baff3c0c0cff3c0c0c51ae51ae51ae51ae,0x3666366636663666feee0cccfeee0ccc03f0030003f00300f0f01000f0f01000595a595a595a595a4b5a4b5a4b5a4b5af3303300f3303300f0303000f0303000,0xa4a44444a4a444440a0eeaee0a0eeaee6566656665666566fcf88c88fcf88c886366636663666366eeea0e0aeeea0e0a5666566656665666feee0444feee0444,0x66006600660066000606060606060606f6f6f6f6f6f6f6f6f088f088f088f0880f880f880f880f880f3c3c3c0f3c3c3c0b0abbaa0b0abbaafb0abbaafb0abbaa,0x272227222722272274447444744474440b080b080b080b0874707470747074706622662266226622bf88bf88bf88bf88d888d888d888d8889900990099009900,0xe4e0e4e0e4e0e4ef1a0f1a0f1a0f1a01f0a1f0a1f0a1f0afe50fe50fe50fe5040ee40ee40ee40ee04ee04ee04ee04ee10fa10fa10fa10fa4744474447444744,0xe2e20000e2e20000fc10fc10fc10fc1010fc10fc10fc10fcd1c0d1c0d1c0d1c03f2e3f2e3f2e3f2ec0eec0eec0eec0ee2eee2eee2eee2eeee0e4e0e4e0e4e0e4,0xdc10dc10dc10dc1032fe32fe32fe32fe30fe30fe30fe30fefe30fe30fe30fe3064646464646464641d0c1d0c1d0c1d0c0c0ceeee0c0ceeeee2eee2eee2eee2ee,0xcceeee00cceeee0ece0ece0ece0ecee0ece0ece0ece0ec0e020e020e020e02fef2fef2fef2fef211cc11cc11cc11ccf1c0f1c0f1c0f1c01f0c1f0c1f0c1f0c,0xfe10fe10fe10fe1010fe10fe10fe10fe1f101f101f101f10f1e0f1e0f1e0f1e01f0e1f0e1f0e1f0e33ee33ee33ee33ee3f0e3f0e3f0e3f0ef3e0f3e0f3e0f3e0,0xe0e0e000e0e0eff0e0e0eff0e0e0efff10000fff10000f1ff0000f1ff000000fefefe00fefefefffefefefffefefefeff0000feff00000efe0efe0efe0efe,0xef000f00ef000f00cccc0c0ccccc0c0caaaa0a0aaaaa0a0af1f00000f1f000000fee0fee0fee0fee0000f0fe0000f0fe0010f0f00010f0f0fef00000fef00000,0xe0ee0000e0eee0ee0000e0ee00000000efee0000efee0000eefe0000eefeffff1110ffff11100000eee00000eee00000feee0000feeefff01110fff01110,0xf0fefefef0fefefe0f0e0e0e0f0e0e0e1100f1001100f10000ee000e00ee000e4444040444440404f1001100f10011000e00ee000e00ee000e00eeee0e00eeee,0xf3d0f3d0f3d0f3d0dcd0dcd0dcd0dcd0c0f2c0f2c0f2c0f232f232f232f232f20eee0e0e0eee0e0efeeefefefeeefefeee0e0e0eee0e0e0eeefefefeeefefefe,0xe2f2e2f2e2f2e2f2d1d0d1d0d1d0d1d0ef22ef22ef22ef22fe22fe22fe22fe22cc22cc22cc22cc22cf02cf02cf02cf02fc20fc20fc20fc203f223f223f223f22,0x30f430f430f430f4f4a0f4a0f4a0f4a0f4b0f4b0f4b0f4b0b0f4b0f4b0f4b0f44f404f404f404f407340734073407340fb40fb40fb40fb40bf04bf04bf04bf04,0x370437043704370400f4f4f400f4f4f4fff4f4f4fff4f4f4f4ff0000f4ff0000fff40000fff40000f404f404f404f404f430f430f430f430f4c4f4c4f4c4f4c4,0xb8fcb8fcb8fcb8fcf4f00000f4f00000e4a0e4a0e4a0e4a0b0fcb0fcb0fcb0fc4f4c4f4c4f4c4f4cfcb0fcb0fcb0fcb04f0a4f0a4f0a4f0aff040404ff040404,0xf0f40000f0f4ffff0f04ffff0f040f440f440f440f44cf44cf44cf44cf44f340f340f340f340fc44fc44fc44fc443f043f043f043f047430743074307430,0xbf0cbf0cbf0cbf0cfbc0fbc0fbc0fbc0fb50fb50fb50fb5040fa40fa40fa40fabb00fbf0bb00fbf0b000f0f0b000f0f00044f0f40044f0f43074307430743074,0xf0404040f040404000044f4000044f4f744f744f744f7444f4e4f4e4f4e4f4ef4e4f4e4f4e4f4e4ef44ef44ef44ef44fe44fe44fe44fe44e4e40000e4e40000,0xfca0fca0fca0fca03f203f203f203f20fc4cfc4cfc4cfc4c0c0cecec0c0cecec0cec0cec0cec0cecf444f4f4f444f4f444f4f4f444f4f4f4f0f4f4f4f0f4f4f4,0xefa0efa0efa0efa0bfa0bfa0bfa0bfa0a500a500a500a5005a005a005a005a001212121212121212dedededededededecca0cca0cca0cca0cf80cf80cf80cf80,0x3272327232723272cd88cd88cd88cd883722372237223722acecacecacecacec5c4c5c4c5c4c5c4c5a0a5a0a5a0a5a0a1b0a1b0a1b0a1b0a5c505c505c505c50,0x8fa08fa08fa08fa5252525252525252fc04fc04fc04fc04c5c0c5c0c5c0c5c03f3a3f3a3f3a3f3ac0fac0fac0fac0fa3afa3afa3afa3afac8d8c8d8c8d8c8d8,0xcfc8cfc8cfc8cfc8cdc8cdc8cdc8cdc83732373237323732cacafafacacafafafacafacafacafaca30fa30fa30fa30fa0cfe0cfe0cfe0cfefe0cfe0cfe0cfe0c,0xfefa0000fefa0032323200323232ff323232ff3232323f323f323f323f32cdc0cdc0cdc0cdc0cdff0000cdff0000fe04fe04fe04fe0404fe04fe04fe04fe,0x3200fafa3200fafa0000c8fa0000c8fac8fa0000c8fa00000000fbfa0000fbfa00ccfafe00ccfafe0000fa320000fa320000fafe0000fafeffff0504ffff0504,0x3332323233323232fa323232fa323232fafefefefafefefe05040404050404040000ccfe0000ccfe0ffa0ffa0ffa0ffa05f005f005f005f033fa33fa33fa33fa,0x3f0a3f0a3f0a3f0acfc4cfc4cfc4cfc4c0cec0cec0cec0ce32fa323232fa3232fefafefefefafefe0405040404050404c8fac8c8c8fac8c8ccfefefeccfefefe,0xcacecacecacecacec5c4c5c4c5c4c5c4fe0afe0afe0afe0af00af00af00af00acc0acc0acc0acc0acf0acf0acf0acf0af302f302f302f302fc08fc08fc08fc08,0xdc0cdc0cdc0cdc0c0cdc0cdc0cdc0cdcdcff0000dcff0000dc88dc88dc88dc88dc8cdc8cdc8cdc8c8cdc8cdc8cdc8cdcef40ef40ef40ef40bf10bf10bf10bf10,0x3f103f103f103f105c0c5c0c5c0c5c0cff8c8c8cff8c8c8cfc8cfc8cfc8cfc8c732273227322732280f080f080f080f000dcdcdc00dcdcdcffdcdcdcffdcdcdc,0xdcd8dcd8dcd8dcd87300330073003300efc0efc0efc0efc0aff0aff0aff0aff00c5c0c5c0c5c0c5cffff3310ffff3310cf40cf40cf40cf40fc50fc50fc50fc50,0x2e0c2e0c2e0c2e0cdc50dcdcdc50dcdc8caf8c8c8caf8c8c50dcdcdc50dcdcdcaf8c8c8caf8c8c8cccdcdcdcccdcdcdcffffaf8cffffaf8c7372737273727372,0x40ea40ea40ea40ea5cfc5cfc5cfc5cfcac0cac0cac0cac0ccac0cac0cac0cac03a303a303a303a3074fc74fc74fc74fcb830b830b830b830e2c0e2c0e2c0e2c0,0xcaa0caa0caa0caaffff0302ffff03020000fca80000fca8fca80000fca80000c0aac0aac0aac0aa51f3000051f30000fe54fe54fe54fe5454fc000054fc0000,0x3050305030503050c0a0c0a0c0a0c0a0fcfafcfafcfafcfa0c0a0c0a0c0a0c0af3faf3faf3faf3fa030a030a030a030a0000f3a20000f3a2f3a20000f3a20000,0x302230223022302203220322032203220000f3f20000f3f2f3f20000f3f2000000f200f200f200f20000fcf80000fcf8fcf80000fcf80000ccaa0000ccaa0000,0xccdcfcfcccdcfcfc33220302332203020044c0c40044c0c4ffeecfceffeecfcecc880c08cc880c080000fcec0000fcecfceefceefceefceecfeecfeecfeecfee,0xffff0d0cffff0d0c54fe54fe54fe54fec0ea0000c0ea0000c0cac0cac0cac0cafcf40000fcf40000f3f10000f3f10000fcfe0000fcfe0000cc8c0c0ccc8c0c0c,0xf444fcccf444fccce0eec0cce0eec0ccefeecfccefeecfcc0eee0ccc0eee0cccfeeefcccfeeefccc0000ecfc0000ecfc88ccf8fc88ccf8fc0000f8fc0000f8fc,0x3f2a3f003f2a3f007350f3f07350f3f0dc50fcf0dc50fcf07300f3007300f300fbfaf3f0fbfaf3f0fefafcf0fefafcf0fb00f300fb00f3004f44cfcc4f44cfcc,0xcfcecfcccfcecfccfcecfcccfcecfcccf3f2f3f0f3f2f3f0fcf8fcf0fcf8fcf0cf8acf00cf8acf00f3a2f300f3a2f3000302030003020300fca8fc00fca8fc00,0x2322030023220300aeee0cccaeee0ccc5444fccc5444fccc5150f3f05150f3f00b0a03000b0a03005450fcf05450fcf00e0a0c000e0a0c00fefe5454fefe5454,0xffea0000ffea0000fbeafbeafbeafbeaea22ea22ea22ea221504150415041504ea2aea2aea2aea2abf80bf80bf80bf80eaeec0cceaeec0cc4544cfcc4544cfcc,0xfcc0fcc0fcc0fcc0eaaa0000eaaa000000eaeaea00eaeaeaffeaeaeaffeaeaeaefeaefeaefeaefeaea0aea0aea0aea0a1510151015101510eaff0000eaff0000,0xc0f30000c0f30000ffff3f0cffff3f0cbfaebfaebfaebfae2e2a2e2a2e2a2e2ac3c30000c3c300003c3c00003c3c0000c0fcc0fcc0fcc0fcfff03f00fff03f00,0xfe02fe02fe02fe02ffa80000ffa80000cacaeaeacacaeaea4540454045404540bfbabfbabfbabfba3a2a3a2a3a2a3a2a3f0c3f003f0c3f005140514051405140,0x5400ff005400ff00ffabff00ffabff00ab00ff00ab00ff00ff54ff00ff54ff00ffff0054ffff005400040004000400040010001000100010fcfc5454fcfc5454,0x54f454f454f454f4f454f454f454f45444445454444454541010545410105454dcdc5454dcdc5454775477547754775454dc54dc54dc54dcdc54dc54dc54dc54,0xfc300000fc300000febafebafebafeba03cc03cc03cc03ccbafebafebafebafe540054545400545454ff545454ff545450505454505054545f545f545f545f54,0xfcf0fc00fcf0fc00f3000300f3000300ff0cfffcff0cfffcaca8aca8aca8aca8feaefeaefeaefeaeaefeaefeaefeaefefc30fc00fc30fc000000fc300000fc30,0x5455545454555454aafefefeaafefefeaaa8a8a8aaa8a8a8fc0c0c0cfc0c0c0cfeaa0000feaa0000fc0cfc00fc0cfc000300f3000300f30000fc000c00fc000c,0xf704f704f704f70400aeaeae00aeaeaeffaeaeaeffaeaeae0e0eaeae0e0eaeaeae22ae22ae22ae228e8e8e8e8e8e8e8e51ff000051ff0000aea2aea2aea2aea2,0xf3f33300f3f33300f0ff000cf0ff000c0cf00cf00cf00cf05dff00005dff0000ff0cf300ff0cf300f00cf00cf00cf00c55f7000055f70000fff30c00fff30c00,0xef20ef20ef20ef20aaaeaeaeaaaeaeae5504040455040404f303f300f303f300a3a2a3a2a3a2a3a2f3c0f300f3c0f300ff3f0c0cff3f0c0ce2a2e2a2e2a2e2a2,0xfafa8a8afafa8a8a00bababa00bababaffbababaffbabababa0aba0aba0aba0aba88ba88ba88ba88ffba0000ffba000045ff000045ff0000ba8aba8aba8aba8a,0x3a3ababa3a3ababaca8aca8aca8aca8acf03cf00cf03cf008b8a8b8a8b8a8b8a30cc30cc30cc30ccefaa0000efaa0000cc30cc30cc30cc300f00ff300f00ff30,0xffff0fccffff0fccf0330000f0330000fc30fcf0fc30fcf0fcf0f0f0fcf0f0f0fdf50000fdf50000f1f50000f1f50000ffff0e0affff0e0aaabababaaabababa,0xeafa0000eafa0000f7f50000f7f50000ffff0b0affff0b0abbfabbfabbfabbfaaaeefafeaaeefafeaaeafafaaaeafafa0000faba0000faba0000faea0000faea,0xcccfcfc0cccfcfcf0f000c0f0f000c0577700005777000050705070507050701150115011501150f3c0f3f0f3c0f3f000f0000000f000000000eafa0000eafa,0x75770000757700000000eeae0000eeae0c0cccfc0c0cccfc5550050055500500fffaafaafffaafaa0000eeea0000eeea0550055005500550affaaffaaffaaffa,0xafaeaeaeafaeaeaefaeaeaeafaeaeaeaf5f4f4f4f5f4f4f4cfc0cfcccfc0cfccc0cfc0ccc0cfc0ccf0fcc0ccf0fcc0cc0000eaee0000eaee0f0ccfcc0f0ccfcc,0x2232323222323232bbbabababbbababaeeeaeaeaeeeaeaeadddcdcdcdddcdcdcfabababafabababa50545454505454540a0e0e0e0a0e0e0ef000f300f000f300,0x54505454545054540e0a0e0e0e0a0e0eff0fff0cff0fff0caeafaeaeaeafaeaeeafaeaeaeafaeaeaf4f5f4f4f4f5f4f4eeaeaeaeeeaeaeae4454545444545454,0x101000001010000aeeeaeaeaeeeaeae54445454544454543222323232223232babbbabababbbabaeaeeeaeaeaeeeaeadcdddcdcdcdddcdcbafabababafababa,0xffb0ffb0ffb0ffb0b000b000b000b0000b0b00000b0b00002f002f002f002f000d000d000d000d00ee00eeeeee00eeeeeeffeeeeeeffeeee0e0e00000e0e0000,0xb300b300b300b3001300130013001300ec00ec00ec00ec0044ff444444ff4444004444440044444440404444404044444440444044404440ffffbb00ffffbb00,0x3b003b003b003b003100310031003100ce00ce00ce00ce00fa00fafafa00fafafafffafafafffafacdcd0000cdcd00003232000032320000cc80cc80cc80cc80,0xf0aaf0aaf0aaf0aa0faa0faa0faa0faa33aa33aa33aa33aa40405050404050507373505073735050ffffaf00ffffaf002323000023230000dcdc0000dcdc0000,0xbb003300bb0033004040c0c04040c0c01100330011003300ee00cc00ee00cc007530753075307530d5c0d5c0d5c0d5c04c0c4c0c4c0c4c0cc040c040c040c040,0xeeaacc00eeaacc00baba3030baba30303322330033223300cc88cc00cc88cc00af000f00af000f0005000f0005000f003232303032323030c8c8c0c0c8c8c0c0,0xffc0ff00ffc0ff00eaeaaaaaeaeaaaaaffff3f00ffff3f00d500d500d500d5001515000015150000afaa0f00afaa0f00faaaf000faaaf000bbaa3300bbaa3300,0xf3000000f30000ff0c0000ff0c000000a200a200a200a25d005d005d005d005151000051510000aeae0000aeae000000c0c0c000c0c0c03f00ff003f00ff00,0xff300000ff3075007500750075004545000045450000baba0000baba0000df00df00df00df00ff20ff20ff20ff200cff00000cff0000f3000000f3000000,0xc0f00000c0f0000f0ccf0ccf0ccf0cccf0fcc00cf0fcc00ccf0ccf0ccf0ccf08a0a8a0a8a0a8a0a030f0000030f0000babaaaaababaaaaaaabaaabaaabaaaba,0xcfcc0f00cfcc0f00fcccf000fcccf0000f0c0f000f0c0f00f0c0f000f0c0f000cf000f00cf000f0003000f0003000f003f0f33003f0f33002a0a2a0a2a0a2a0a,0xccfc0000ccfc0000a222a222a222a2220333000003330000fccc0000fccc00003f330f003f330f00f333f000f333f0000f030f000f030f003f000f003f000f00,0x3303330033033300cc0ccc00cc0ccc003f0033003f003300cf00cc00cf00cc00f0f0c0c0f0f0c0c02a222a222a222a223033000030330000cfcc0000cfcc0000,0xccc0c0c0ccc0c0cfcccfcfcfcccfcfcfaaafafafaaafafa3033303030333030c0ccc0c0c0ccc0c0eeaaeeeeeeaaeeeeccc0c0c0ccc0c0c0]
def g_in2:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def g_in3:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def g_in4:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def g_in5:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def g_in6:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def s0_T:Nat:=0x1818181818181818
def s0_R:List Nat:=[0,1,2]
def s0_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem s0_B:baseOK s0_T s0_R s0_E=true:=by decide+kernel
def s0_Z:List SliceD:=[]
theorem s0_Z_ok:∀ s ∈ s0_Z,SliceProp true s0_R s0_T s:=fun _ h=>by cases h
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[3,4],[0,1,2,5,6,7])
theorem s0_tp:TabsP true s0_R s0_T s0_t:=mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide+kernel)
def s0_PM:List Nat:=[8,16]
def s0_QM:List Nat:=[1,2,4,32,64,0x80]
def s0_C16:=toC16 s0_t.cuts
theorem s0_cfg:DagCfg true s0_R s0_T s0_E s0_t 0 63 64 65 0xfff s0_PM s0_QM s0_C16:=mkDagCfg s0_B s0_tp (by decide+kernel)
def s0_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s0s:=Packed.states g_in3 g_bank 11
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 15 [0x18291840a0112884343047a5480d023d0266584e88c04fc0898725519]
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nx:=[]) (s0h 0 3 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl (by decide+kernel)
def s0_x_2:=toC256 s0_d_2
def s0_d_3:=s0s 12 [0x18050000700c023c081a8100132090a8f]
theorem s0_l_3:LevelN true s0_T 3 s0_d_3:=levelStep_fast (nx:=s0_x_2) (s0h 12 3 [0x340d00d]) s0_cfg s0_l_2 rfl (by decide+kernel)
def s0_x_3:=toC256 s0_d_3
def s0_d_4:=s0s 1 [63]
theorem s0_l_4:LevelN true s0_T 4 s0_d_4:=levelStep_fast (nx:=s0_x_3) (s0h 6 3 [0]) s0_cfg s0_l_3 rfl (by decide+kernel)
theorem s0_L:LowN true s0_R s0_T 5:=lowSearch s0_B s0_l_4 (by decide+kernel)

def s1_T:Nat:=0xe8e8e8e8e8e8e8e8
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
def s1_Z:List SliceD:=[]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=fun _ h=>by cases h
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[3,5,6,7],[0,1,2,4])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide+kernel)
def s1_PM:List Nat:=[8,32,64,0x80]
def s1_QM:List Nat:=[1,2,4,16]
def s1_C16:=toC16 s1_t.cuts
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 0 15 16 0x1111 0xffff s1_PM s1_QM s1_C16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s1s:=Packed.states g_in3 g_bank 11
def s1h:=Packed.hints s1_code
def s1_d_3:=s1s 1 [63]
theorem s1_l_3:LevelN true s1_T 3 s1_d_3:=levelStep_fast (nx:=[]) (s1h 0 3 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl (by decide+kernel)
theorem s1_L:LowN true s1_R s1_T 4:=lowSearch s1_B s1_l_3 (by decide+kernel)

def s2_T:Nat:=0xacacacacacacacac
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
def s2_Z:List SliceD:=[]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=fun _ h=>by cases h
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[2,3,5,7],[0,1,4,6])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide+kernel)
def s2_PM:List Nat:=[4,8,32,0x80]
def s2_QM:List Nat:=[1,2,16,64]
def s2_C16:=toC16 s2_t.cuts
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 0 15 16 0x1111 0xffff s2_PM s2_QM s2_C16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s2s:=Packed.states g_in3 g_bank 11
def s2h:=Packed.hints s2_code
def s2_d_2:=s2s 1 [63]
theorem s2_l_2:LevelN true s2_T 2 s2_d_2:=levelStep_fast (nx:=[]) (s2h 0 3 [0]) s2_cfg (LevelN_nil true s2_T 1) rfl (by decide+kernel)
theorem s2_L:LowN true s2_R s2_T 3:=lowSearch s2_B s2_l_2 (by decide+kernel)

def s3_T:Nat:=0xabe8abe8abe8abe8
def s3_R:List Nat:=[0,1,2,3]
def s3_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
theorem s3_s_0:SliceProp true s3_R s3_T (0xf0f0f0f0f0f0f0f,3,[0,3,1],false):=mkSlice (w:=0) s3_B s2_B s2_L (by decide+kernel)
theorem s3_s_1:SliceProp true s3_R s3_T (0x3333333333333333,3,[0,3,2],false):=mkSlice (w:=0) s3_B s2_B s2_L (by decide+kernel)
theorem s3_s_2:SliceProp true s3_R s3_T (0xff00ff00ff00ff,4,[0,1,2],false):=mkSlice (w:=0) s3_B s1_B s1_L (by decide+kernel)
theorem s3_s_3:SliceProp true s3_R s3_T (0x5555555555555555,5,[1,2,3],false):=mkSlice (w:=0) s3_B s0_B s0_L (by decide+kernel)
def s3_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[0,3,1],false),(0x3333333333333333,3,[0,3,2],false),(0xff00ff00ff00ff,4,[0,1,2],false),(0x5555555555555555,5,[1,2,3],false)]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=by
 intro s hs;simp only [s3_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s3_s_0
 · exact s3_s_1
 · exact s3_s_2
 · exact s3_s_3
def s3_C:=uC [0x21a10680c43420901840040a0308020620c40c20c8188110308220620a40c40481840903006008008000f]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[3,5,6,7,8,9,11,13,15],[0,1,2,4,10,12,14])
set_option maxHeartbeats 0 in
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide+kernel)) (by decide+kernel)
def s3_PM:List Nat:=[8,32,64,0x80,0x100,0x200,0x800,0x2000,0x8000]
def s3_QM:List Nat:=[1,2,4,16,0x400,0x1000,0x4000]
def s3_C16:=toC16 s3_t.cuts
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 15 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s3_PM s3_QM s3_C16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (25,6) else (19,6)) else (26,5)) else (65542,4)) else (65544,3)) else (bif bt v 2 then (65541,3) else (65537,3))) else (bif bt v 1 then (bif bt v 2 then (2,3) else (1,3)) else (0,2)))
def s3s:=Packed.states g_in4 g_bank 11
def s3h:=Packed.hints s3_code
def s3_d_2:=s3s 3 [0xd25287022a3e055c4023]
theorem s3_l_2:LevelN true s3_T 2 s3_d_2:=levelStep_fast (nx:=[]) (s3h 0 18 [0]) s3_cfg (LevelN_nil true s3_T 1) rfl (by decide+kernel)
def s3_x_2:=toC256 s3_d_2
def s3_d_3:=s3s 10 [0x1ce1d69294380146a91a2aca4381132b1263823444a4033]
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nx:=s3_x_2) (s3h 6 18 [0xafbe14b]) s3_cfg s3_l_2 rfl (by decide+kernel)
def s3_x_3:=toC256 s3_d_3
def s3_d_4:=s3s 22 [0x668e43ed25278648e03e71523da0c577787d8f9c14b6ef4c3d00831f548d15e521c00b6d043d00394c4a5f]
theorem s3_l_4:LevelN true s3_T 4 s3_d_4:=levelStep_fast (nx:=s3_x_3) (s3h 31 18 [0xf3f11552ba77e5479d2749d6dfc5484e9]) s3_cfg s3_l_3 rfl (by decide+kernel)
def s3_x_4:=toC256 s3_d_4
def s3_d_5:=s3s 8 [0x2a0d04a0700c02800039f]
theorem s3_l_5:LevelN true s3_T 5 s3_d_5:=levelStep_fast (nx:=s3_x_4) (s3h 94 18 [0x25abfd84432e182fc1725da71ca5b76110c3882fc4323b74cb90e3ac6dd85dc24e134eb187614708b8f3183e93ca52c441d]) s3_cfg s3_l_4 rfl (by decide+kernel)
def s3_x_5:=toC256 s3_d_5
def s3_d_6:=s3s 1 [0x7f]
theorem s3_l_6:LevelN true s3_T 6 s3_d_6:=levelStep_fast (nx:=s3_x_5) (s3h 6 18 [0x1bcde]) s3_cfg s3_l_5 rfl (by decide+kernel)
theorem s3_L:LowN true s3_R s3_T 7:=lowSearch s3_B s3_l_6 (by decide+kernel)

def s4_T:Nat:=0x1898189818981898
def s4_R:List Nat:=[0,1,2,3]
def s4_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,7,15)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
theorem s4_s_0:SliceProp true s4_R s4_T (0xff00ff00ff00ff00,5,[0,1,2],false):=mkSlice (w:=8) s4_B s0_B s0_L (by decide+kernel)
def s4_Z:List SliceD:=[(0xff00ff00ff00ff00,5,[0,1,2],false)]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=by
 intro s hs;simp only [s4_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s4_s_0
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[3,4,7,11,12],[0,1,2,5,6,8,9,10,13,14,15])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide+kernel)) (by decide+kernel)
def s4_PM:List Nat:=[8,16,0x80,0x800,0x1000]
def s4_QM:List Nat:=[1,2,4,32,64,0x100,0x200,0x400,0x2000,0x4000,0x8000]
def s4_C16:=toC16 s4_t.cuts
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 1 0x7ff 0x800 0x100200400801 0x7fffffffffffff s4_PM s4_QM s4_C16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s4s:=Packed.states g_in4 g_bank 11
def s4h:=Packed.hints s4_code
def s4_d_5:=s4s 1 [0x7f]
theorem s4_l_5:LevelN true s4_T 5 s4_d_5:=levelStep_fast (nx:=[]) (s4h 0 4 [0]) s4_cfg (LevelN_nil true s4_T 4) rfl (by decide+kernel)
theorem s4_L:LowN true s4_R s4_T 6:=lowSearch s4_B s4_l_5 (by decide+kernel)

def s5_T:Nat:=0x6666666666666666
def s5_R:List Nat:=[0,1]
def s5_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
def s5_Z:List SliceD:=[]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=fun _ h=>by cases h
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[1,2],[0,3])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide+kernel)
def s5_PM:List Nat:=[2,4]
def s5_QM:List Nat:=[1,8]
def s5_C16:=toC16 s5_t.cuts
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 0 3 4 5 15 s5_PM s5_QM s5_C16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s5s:=Packed.states g_in2 g_bank 11
def s5h:=Packed.hints s5_code
def s5_d_2:=s5s 1 [31]
theorem s5_l_2:LevelN true s5_T 2 s5_d_2:=levelStep_fast (nx:=[]) (s5h 0 3 [0]) s5_cfg (LevelN_nil true s5_T 1) rfl (by decide+kernel)
theorem s5_L:LowN true s5_R s5_T 3:=lowSearch s5_B s5_l_2 (by decide+kernel)

def s6_T:Nat:=0x606060606060606
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0xf0f0f0f0f0f0f0f,3,[0,1],false):=mkSlice (w:=0) s6_B s5_B s5_L (by decide+kernel)
def s6_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[0,1],false)]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=by
 intro s hs;simp only [s6_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s6_s_0
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[1,2],[0,3,4,5,6,7])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide+kernel)) (by decide+kernel)
def s6_PM:List Nat:=[2,4]
def s6_QM:List Nat:=[1,8,16,32,64,0x80]
def s6_C16:=toC16 s6_t.cuts
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 1 63 64 65 0xfff s6_PM s6_QM s6_C16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s6s:=Packed.states g_in3 g_bank 11
def s6h:=Packed.hints s6_code
def s6_d_3:=s6s 1 [63]
theorem s6_l_3:LevelN true s6_T 3 s6_d_3:=levelStep_fast (nx:=[]) (s6h 0 4 [0]) s6_cfg (LevelN_nil true s6_T 2) rfl (by decide+kernel)
theorem s6_L:LowN true s6_R s6_T 4:=lowSearch s6_B s6_l_3 (by decide+kernel)

def s7_T:Nat:=0x9898989898989898
def s7_R:List Nat:=[0,1,2]
def s7_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0xf0f0f0f0f0f0f0f0,3,[0,1],true):=mkSlice (w:=4) s7_B s5_B s5_L (by decide+kernel)
def s7_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],true)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s7_s_0
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[3,4,7],[0,1,2,5,6])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[8,16,0x80]
def s7_QM:List Nat:=[1,2,4,32,64]
def s7_C16:=toC16 s7_t.cuts
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 1 31 32 0x421 0x7fff s7_PM s7_QM s7_C16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s7s:=Packed.states g_in3 g_bank 11
def s7h:=Packed.hints s7_code
def s7_d_3:=s7s 1 [63]
theorem s7_l_3:LevelN true s7_T 3 s7_d_3:=levelStep_fast (nx:=[]) (s7h 0 4 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl (by decide+kernel)
theorem s7_L:LowN true s7_R s7_T 4:=lowSearch s7_B s7_l_3 (by decide+kernel)

def s8_T:Nat:=0xead8ead8ead8ead8
def s8_R:List Nat:=[0,1,2,3]
def s8_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
theorem s8_s_0:SliceProp true s8_R s8_T (0x3030303030303030,3,[0,3],true):=mkSlice (w:=4) s8_B s5_B s5_L (by decide+kernel)
theorem s8_s_1:SliceProp true s8_R s8_T (0xff00ff00ff00ff,3,[1,2,0],false):=mkSlice (w:=0) s8_B s2_B s2_L (by decide+kernel)
theorem s8_s_2:SliceProp true s8_R s8_T (0xf0f0f0f0f0f0f0f0,4,[0,3,1],true):=mkSlice (w:=4) s8_B s6_B s6_L (by decide+kernel)
theorem s8_s_3:SliceProp true s8_R s8_T (0x3333333333333333,4,[0,3,2],false):=mkSlice (w:=0) s8_B s7_B s7_L (by decide+kernel)
def s8_Z:List SliceD:=[(0x3030303030303030,3,[0,3],true),(0xff00ff00ff00ff,3,[1,2,0],false),(0xf0f0f0f0f0f0f0f0,4,[0,3,1],true),(0x3333333333333333,4,[0,3,2],false)]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=by
 intro s hs;simp only [s8_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s8_s_0
 · exact s8_s_1
 · exact s8_s_2
 · exact s8_s_3
def s8_C:=uC [0x60080080004]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[3,4,6,7,9,11,13,14,15],[0,1,2,5,8,10,12])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide+kernel)) (by decide+kernel)
def s8_PM:List Nat:=[8,16,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def s8_QM:List Nat:=[1,2,4,32,0x100,0x400,0x1000]
def s8_C16:=toC16 s8_t.cuts
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 4 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s8_PM s8_QM s8_C16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65544,2) else (65537,2)) else (0,1))
def s8s:=Packed.states g_in4 g_bank 11
def s8h:=Packed.hints s8_code
def s8_d_3:=s8s 2 [0x2fe5c27db]
theorem s8_l_3:LevelN true s8_T 3 s8_d_3:=levelStep_fast (nx:=[]) (s8h 0 7 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl (by decide+kernel)
def s8_x_3:=toC256 s8_d_3
def s8_d_4:=s8s 3 [0x37c443e197]
theorem s8_l_4:LevelN true s8_T 4 s8_d_4:=levelStep_fast (nx:=s8_x_3) (s8h 1 7 [3]) s8_cfg s8_l_3 rfl (by decide+kernel)
def s8_x_4:=toC256 s8_d_4
def s8_d_5:=s8s 1 [0x7f]
theorem s8_l_5:LevelN true s8_T 5 s8_d_5:=levelStep_fast (nx:=s8_x_4) (s8h 4 7 [25]) s8_cfg s8_l_4 rfl (by decide+kernel)
theorem s8_L:LowN true s8_R s8_T 6:=lowSearch s8_B s8_l_5 (by decide+kernel)

def s9_T:Nat:=0xa8cca8cca8cca8cc
def s9_R:List Nat:=[0,1,2,3]
def s9_E:List (Nat×Nat×Nat):=[(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
def s9_Z:List SliceD:=[]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=fun _ h=>by cases h
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide+kernel)
def s9_PM:List Nat:=[4,8,64,0x80,0x800,0x2000,0x8000]
def s9_QM:List Nat:=[1,2,16,32,0x100,0x200,0x400,0x1000,0x4000]
def s9_C16:=toC16 s9_t.cuts
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 0 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s9_PM s9_QM s9_C16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s9s:=Packed.states g_in4 g_bank 11
def s9h:=Packed.hints s9_code
def s9_d_3:=s9s 1 [0x7f]
theorem s9_l_3:LevelN true s9_T 3 s9_d_3:=levelStep_fast (nx:=[]) (s9h 0 3 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl (by decide+kernel)
theorem s9_L:LowN true s9_R s9_T 4:=lowSearch s9_B s9_l_3 (by decide+kernel)

def s10_T:Nat:=0xbcbcbcbcbcbcbcbc
def s10_R:List Nat:=[0,1,2]
def s10_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s10_B s5_B s5_L (by decide+kernel)
def s10_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s10_s_0
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[2,3,4,5,7],[0,1,6])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[4,8,16,32,0x80]
def s10_QM:List Nat:=[1,2,64]
def s10_C16:=toC16 s10_t.cuts
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 1 7 8 0x1249 0x7fff s10_PM s10_QM s10_C16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s10s:=Packed.states g_in3 g_bank 11
def s10h:=Packed.hints s10_code
def s10_d_3:=s10s 1 [63]
theorem s10_l_3:LevelN true s10_T 3 s10_d_3:=levelStep_fast (nx:=[]) (s10h 0 4 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl (by decide+kernel)
theorem s10_L:LowN true s10_R s10_T 4:=lowSearch s10_B s10_l_3 (by decide+kernel)

def s11_T:Nat:=0xabe8ebc8abe8ebc8
def s11_R:List Nat:=[0,1,2,3,4]
def s11_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,5,21)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0x550000005500,3,[1,2],true):=mkSlice (w:=8) s11_B s5_B s5_L (by decide+kernel)
theorem s11_s_1:SliceProp true s11_R s11_T (0x5500550055005500,4,[4,1,2],true):=mkSlice (w:=8) s11_B s10_B s10_L (by decide+kernel)
theorem s11_s_2:SliceProp true s11_R s11_T (0xff000000ff0000,4,[0,1,2],false):=mkSlice (w:=16) s11_B s1_B s1_L (by decide+kernel)
theorem s11_s_3:SliceProp true s11_R s11_T (0xf0f00000f0f,3,[0,3,1],false):=mkSlice (w:=0) s11_B s2_B s2_L (by decide+kernel)
theorem s11_s_4:SliceProp true s11_R s11_T (0x5555000055550000,5,[1,2,3],false):=mkSlice (w:=16) s11_B s0_B s0_L (by decide+kernel)
theorem s11_s_5:SliceProp true s11_R s11_T (0x3333333333333333,4,[0,3,4,2],false):=mkSlice (w:=0) s11_B s9_B s9_L (by decide+kernel)
theorem s11_s_6:SliceProp true s11_R s11_T (0x3333000033330000,3,[0,3,2],false):=mkSlice (w:=16) s11_B s2_B s2_L (by decide+kernel)
theorem s11_s_7:SliceProp true s11_R s11_T (0xf0f00000f0f0000,3,[0,3,1],false):=mkSlice (w:=16) s11_B s2_B s2_L (by decide+kernel)
theorem s11_s_8:SliceProp true s11_R s11_T (0x5555555555555555,6,[1,2,3,4],false):=mkSlice (w:=0) s11_B s4_B s4_L (by decide+kernel)
theorem s11_s_9:SliceProp true s11_R s11_T (0xffff0000ffff,6,[1,0,3,2],false):=mkSlice (w:=0) s11_B s8_B s8_L (by decide+kernel)
theorem s11_s_10:SliceProp true s11_R s11_T (0xffff0000ffff0000,7,[0,1,2,3],false):=mkSlice (w:=16) s11_B s3_B s3_L (by decide+kernel)
def s11_Z:List SliceD:=[(0x550000005500,3,[1,2],true),(0x5500550055005500,4,[4,1,2],true),(0xff000000ff0000,4,[0,1,2],false),(0xf0f00000f0f,3,[0,3,1],false),(0x5555000055550000,5,[1,2,3],false),(0x3333333333333333,4,[0,3,4,2],false),(0x3333000033330000,3,[0,3,2],false),(0xf0f00000f0f0000,3,[0,3,1],false),(0x5555555555555555,6,[1,2,3,4],false),(0xffff0000ffff,6,[1,0,3,2],false),(0xffff0000ffff0000,7,[0,1,2,3],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s11_s_0
 · exact s11_s_1
 · exact s11_s_2
 · exact s11_s_3
 · exact s11_s_4
 · exact s11_s_5
 · exact s11_s_6
 · exact s11_s_7
 · exact s11_s_8
 · exact s11_s_9
 · exact s11_s_10
def s11_C:=uC [0x18a2142004104144110504084020410f08240830c428408820c490a10420820c410050c888320a08108041020a4104048208984120810721420842840c820839041131824122064244188508290a01210541410041060884840108092181412024604848419040822101064202088200700c10241002804006008008002c,0x61480c415850c3101882b0a28319110561420a30c82861441905007082a0408d10040831440620ac2862480c415850c888220a18910541431220e82844c20d040828c520a08e10140850620a208c2864441d050c9082a0a112185414124312828a4c4144118508684120409118a41422230c828644415050c290a1a,0x31430a20ac2862861480c416050c48c320a00d10440821a10681003c41102006082a0408c10140830a20a828614629050478802040b]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[3,6,7,8,9,11,13,14,15,19,21,22,23,24,25,27,29,31],[0,1,2,4,5,10,12,16,17,18,20,26,28,30])
set_option maxHeartbeats 0 in
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[8,64,0x80,0x100,0x200,0x800,0x2000,0x4000,0x8000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x8000000,0x20000000,0x80000000]
def s11_QM:List Nat:=[1,2,4,16,32,0x400,0x1000,0x10000,0x20000,0x40000,0x100000,0x4000000,0x10000000,0x40000000]
def s11_C16:=toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 81 0x3fff 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s11_PM s11_QM s11_C16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (828,11) else (648,11)) else (bif bt v 10 then (644,11) else (633,11))) else (bif bt v 9 then (bif bt v 10 then (629,11) else (621,11)) else (bif bt v 10 then (351,11) else (101,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (100,11) else (97,11)) else (bif bt v 10 then (89,11) else (88,11))) else (bif bt v 9 then (bif bt v 10 then (86,11) else (57,11)) else (bif bt v 10 then (53,11) else (52,11))))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (51,11) else (50,11)) else (bif bt v 10 then (49,11) else (45,11))) else (bif bt v 9 then (bif bt v 10 then (44,11) else (42,11)) else (bif bt v 10 then (40,11) else (39,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (38,11) else (37,11)) else (95,10)) else (bif bt v 9 then (94,10) else (85,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (84,10) else (48,10)) else (bif bt v 9 then (43,10) else (35,10))) else (bif bt v 8 then (bif bt v 9 then (33,10) else (32,10)) else (bif bt v 9 then (30,10) else (29,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (28,10) else (27,10)) else (34,9)) else (bif bt v 8 then (31,9) else (26,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (25,9) else (24,9)) else (bif bt v 8 then (23,9) else (22,9))) else (bif bt v 7 then (bif bt v 8 then (21,9) else (17,9)) else (65540,8))) else (bif bt v 6 then (bif bt v 7 then (65538,8) else (20,8)) else (bif bt v 7 then (19,8) else (16,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (15,8) else (14,8)) else (bif bt v 7 then (13,8) else (12,8))) else (bif bt v 6 then (bif bt v 7 then (4,8) else (3,8)) else (18,7))) else (bif bt v 5 then (bif bt v 6 then (11,7) else (5,7)) else (65539,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (7,6) else (6,6)) else (65544,5)) else (bif bt v 4 then (65541,5) else (10,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (9,5) else (8,5)) else (65543,4)) else (bif bt v 3 then (65542,4) else (65537,4)))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (2,4) else (1,4)) else (0,3)) else (65536,2)))
def s11s:=Packed.states g_in5 g_bank 11
def s11h:=Packed.hints s11_code
abbrev s11L3:=LevelN true s11_T 3
theorem s11g3 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s11_T 2 81 0x3fff 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s11_PM s11_QM s11_C16 [] Wp hs=true):s11L3 Wp:=levelStep_fast (nx:=[]) hs s11_cfg (LevelN_nil true s11_T 2) rfl h
def s11d3_0:=s11s 40 [0xa88269142638a67bb3026ec26b08c8895a620bb3011211914574c6d046110ab0cd04122ab016ea44c3811a196082343d67c110ab6b3152b8168f62211ae07e8f486209c0531c49e40418fa04404d2838229130a1b308d60128a68231908d9fe0c7c0118a47e11a30f90c068d4153c39c0ac4c217a0871f808b1b0f3011a087d1,0x34272]
set_option maxHeartbeats 0 in
theorem s11l3_0:s11L3 s11d3_0:=s11g3 (s11h 0 84 [0]) (by decide+kernel)
def s11d3_1:=s11s 40 [0x16886ab090b551450588e4702d411a3f01b41dac8abaa2a9ad3016a4d6c0b9163c69a085ada087c04ad5163e0a3f229daecc1548450b1a2384ad51f108d18260ca9d62098d18270254e3821f11b438e82679a4c0871f809e602203623e0355895730885532581c216e18f8141136843e111a148a8f819f18aea13241342727d1,0x8514a5a4d5305125642a8b3810b96]
set_option maxHeartbeats 0 in
theorem s11l3_1:s11L3 s11d3_1:=s11g3 (s11h 0 84 [0]) (by decide+kernel)
def s11d3_2:=s11s 4 [0x68c62569c249810fc9f01841a1547c5]
set_option maxHeartbeats 0 in
theorem s11l3_2:s11L3 s11d3_2:=s11g3 (s11h 0 84 [0]) (by decide+kernel)
def s11_d_3:=(s11d3_0++(s11d3_1++s11d3_2))
theorem s11_l_3:s11L3 s11_d_3:=(LA s11l3_0 (LA s11l3_1 s11l3_2))
def s11_x_3:=toC256 s11_d_3
abbrev s11L4:=LevelN true s11_T 4
theorem s11g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s11_T 3 81 0x3fff 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s11_PM s11_QM s11_C16 s11_x_3 Wp hs=true):s11L4 Wp:=levelStep_fast (nx:=s11_x_3) hs s11_cfg s11_l_3 rfl h
def s11d4_0:=s11s 40 [0x1061a8e11a4aa83c1061843e15c82c6c38c095e1394d458c8f04a3e418c8cc28e2c6f98a8251cc0c64609f2ab7bb2353c69931171cc00b19a3e2622e598b1b2a69b13d792a843c401a52778132a68b9bc1061f314cb44594d458d7315c979928b19a62a11aabdf9928234c56f1862590e3c20e442181065c7d5]
set_option maxHeartbeats 0 in
theorem s11l4_0:s11L4 s11d4_0:=s11g4 (s11h 9 84 [0xfc710fc4715d]) (by decide+kernel)
def s11d4_1:=s11s 40 [0xfc81d231e8b7f54536e0c7a1d103657f5469463d07b4a00e5a6b0ae90aa9d8535686ca081a77f096a5bd86950e8261e08c6ac4ac12a10e48b29f0d4cd13c131b59a93ca68418c5278738358a8c2361000871f8358958e08d489c905ef645a11a4aac1804c3f64d4f0452a60c70c3255087d5]
set_option maxHeartbeats 0 in
theorem s11l4_1:s11L4 s11d4_1:=s11g4 (s11h 9 87 [0x2534fd7fafe5fd6131]) (by decide+kernel)
def s11d4_2:=s11s 40 [0xb62366318043dac0d98a61504b14c54187d42d2a19958614d4f0665435c72d1a801b36010e5b0394366ca8f6c863104b16a0468c3f42682968d9d6515fd51c28c786455043aa1f488d9aaaf07b5588d986515795028cf94412ab20636211a568223f0a33e5617c7a49a350e88cfea87c341242ea7616d21655aaeeb511918f5d,0x10c61e913]
set_option maxHeartbeats 0 in
theorem s11l4_2:s11L4 s11d4_2:=s11g4 (s11h 20 90 [0xdfd3f18fc2629f9ce3f49ac26b5e3d84c662b]) (by decide+kernel)
def s11d4_3:=s11s 40 [0x13452ff99227100821f1520539c086545c365133d1b101b2c9e448ab1931b86ca6c8a533101b2c300468f931910ec05c347c261836521009f1f0a88c90537f20748445bfae30d70d88b4b040d95fcc94e208041390e4b887c0089a8d998402279a08c4adf10d9a7463d1c9e1cb46a04587c62006cd24c10ea811388b4b8675]
set_option maxHeartbeats 0 in
theorem s11l4_3:s11L4 s11d4_3:=s11g4 (s11h 14 84 [0xf7fdf6fe9fc7e03115fd3f897f0188015c01881]) (by decide+kernel)
def s11d4_4:=s11s 40 [0x103969a2f0db0127045a68b877a06ca081a74f95095d06d53504cb8c982d56103b0b301302559719594c3901b1699445b474f3262830f40087c554169a6a51e2b8208c5400778e3e2771625e1ac43488670fabcaaee046a0f80f021f18881750d93e2b304fc8a05f923881737c7d5]
set_option maxHeartbeats 0 in
theorem s11l4_4:s11L4 s11d4_4:=s11g4 (s11h 0 84 [0]) (by decide+kernel)
def s11d4_5:=s11s 40 [0x1f3c059c3e83e48612ac1648aacb1f420095686705a591f131cd2e8778570a12cb0ce122593e521de58840d02e651e9787b0dff28e0820a3e2a1de81b246040d1f0f22f48ab08ad10941b5339857b4260ef47c3b8bc21b532bda3e1d43f713a1c66decb569b445b64978731bf65ac3894086f41e2d357]
set_option maxHeartbeats 0 in
theorem s11l4_5:s11L4 s11d4_5:=s11g4 (s11h 1 84 [14]) (by decide+kernel)
def s11d4_6:=s11s 40 [0x1c19642e2926d901364f989c196aa2245223e025e2343f0073d67116371495aa6ba1f4c04bc448de21d221507bd03ac64d0b8f7b03ae0043e2a5901204aa5c21932d5434ec04ba6a87c81c64d1013550206c92f1061f1a10e34269857a1e606c917f8116b1021f1032bba089ac3f924362d2ca51f133e70955b]
set_option maxHeartbeats 0 in
theorem s11l4_6:s11L4 s11d4_6:=s11g4 (s11h 0 84 [0]) (by decide+kernel)
def s11d4_7:=s11s 40 [0x255970df9928e2e632685ff3251c9bc64d170eb2ef634556c4d87c39c7bd3b1322f12f358ca873ab625c76686592ed3e1fecb92ad2483f68df44709caa6342cca8a5ad43553904b995c8816aad22b5c9569041fb4ec4a8fc498bc6544252745d43eb648ba2ea1f593a1d61191f1510d38357]
set_option maxHeartbeats 0 in
theorem s11l4_7:s11L4 s11d4_7:=s11g4 (s11h 1 84 [1]) (by decide+kernel)
def s11d4_8:=s11s 40 [0x57d23d374c15e212c39c29641e15e212c39c284aa136c2bd0f2ab20ef222910345c3bd03649ff8425270e90ef41e162c04e191f271420fa070c8f919379a1a5e27c7e2745f905cd0f4d745f604ab26d3a87d28bdc70c8f89881926aa350a2e15ee19188cb0917f323e0e232848a97fc81d2a7783268ccb3017e647c7]
set_option maxHeartbeats 0 in
theorem s11l4_8:s11L4 s11d4_8:=s11g4 (s11h 0 84 [0]) (by decide+kernel)
def s11d4_9:=s11s 40 [0x45a95c3be2cd1d6a96a743c3be2c5172a520d923f3055923e161de81b28b03d101de81b29b8af5cac0a6ce1dc2ae2b43e1de3069d8ab11521f70486ab8a70fabf8a4a3a10a9b03650d8d18b4923e1770525114a2069d8a30f92b881a2e9ae8d4a1c684df38543fb2d43bc425171493a8da877a1a8d05a44252ed461f3e90af4f]
set_option maxHeartbeats 0 in
theorem s11l4_9:s11L4 s11d4_9:=s11g4 (s11h 0 84 [0]) (by decide+kernel)
def s11d4_10:=s11s 40 [0xa1c5974308ba6a0904047450ecc8c68f84c40445510190e221fb19a85e105a220219951d1088d45043103e2a68e3a845c954404d38c6821f18865ccae410141f1811a3e133c1028cf8a938ad4f25c22285a8222d42e1028d551012b9c48ea1028d55047128bbc588ccf09faaa1160d1a9851c4fc22953009439e508982087d5,0x822e9a8a]
set_option maxHeartbeats 0 in
theorem s11l4_10:s11L4 s11d4_10:=s11g4 (s11h 6 84 [0x631747018c1]) (by decide+kernel)
def s11d4_11:=s11s 40 [0xeb8f956ab07cf045c7cac5e83e08c282c08961e0cca8feae4d44c47451d3c87820cc38a0a0f041971f45c83a2968a0a0f041971f450b51d14b45050d820cb8fc88e8a72098b0c6c86b51f291417c83b91a282341882711101ec9d8bb0f873982a762e45e20222e8bc65899821174bc5b87e3078a2e28287168e8a50808e087d5,0x412]
set_option maxHeartbeats 0 in
theorem s11l4_11:s11L4 s11d4_11:=s11g4 (s11h 7 84 [0x7bff7ff7fbff7f1]) (by decide+kernel)
def s11d4_12:=s11s 40 [0x208d70518d07e807216ad7117c13408920c9e1c0863da1e0ce4435d38bc581487221fb592a7f1070a9cac4e304a044b0f0665435d6a5229c8255640c6c423503f4968290e443f42103ea62fc3d0d72030f9886e878a0f585655385549a48674260ec2af51c2d7207c5244eac43f43103e6109d9010f8c41385c7c9a63bb]
set_option maxHeartbeats 0 in
theorem s11l4_12:s11L4 s11d4_12:=s11g4 (s11h 4 101 [0x5d8ff1]) (by decide+kernel)
def s11d4_13:=s11s 40 [0xa941103f05209dcc028c161521b9a89048e9b0af4681387221e6c54215cd809c885bb1538142e42601103e853c19551ed0d746b6987dac54a45a04d4435553a158755261ee18690722616c1492aa09abdc7c04e487447a54c844867223faac5185a4414808d3f80967090521e04c243f5c26412ab911e962a7a406209d1]
set_option maxHeartbeats 0 in
theorem s11l4_13:s11L4 s11d4_13:=s11g4 (s11h 15 102 [0x3deae8cca62bab5d5d]) (by decide+kernel)
def s11d4_14:=s11s 40 [0xa445609e1a3e27493a61130e8a2dd41161f31849a880931fd3e9631c7b307451d1fd46a80a3a131a9a90d717200d6a3e91100995343d69c9848c54c82868b4c281046863e070ab20c5b67952a97985d481f190ab42a5279048baa7630c07c2af73c0a2ab910ab68a0939da6670c4486e3e91ccc31162a54a09a17306203a69d1,70]
set_option maxHeartbeats 0 in
theorem s11l4_14:s11L4 s11d4_14:=s11g4 (s11h 10 105 [0x1ef8e2131984c26bab]) (by decide+kernel)
def s11d4_15:=s11s 40 [0x1b72cfc31612268a1f234eb25fc0064c49d05acd23338d52a15619a282455513a581e6a1016ec0efb0454130282c5720268a207ed857739981391089657933104d44a2a742e958b668d0a6911009a29834ca49ac43078d316987dac1e910c2a6a43488804d1423594827868327119887880411a7c7]
set_option maxHeartbeats 0 in
theorem s11l4_15:s11L4 s11d4_15:=s11g4 (s11h 12 108 [0x98cca7dfc56132984c471]) (by decide+kernel)
def s11d4_16:=s11s 40 [0x421e7c2660c73c21f1f152d941d55c8f893a11211954570ea201243f110a96c4b332fa2fe2099954c68d8840b2631910e882554d0c66278432a9da87de8eda10c56830f2992ce0234d440087a710864c002347d45408ba3920504c001f11c7c4e62c42e601287b42071f134eb23fc14487cb]
set_option maxHeartbeats 0 in
theorem s11l4_16:s11L4 s11d4_16:=s11g4 (s11h 14 84 [0x1cc01c81fdf01cc01c8f7fdf101c4f7fdf01c41]) (by decide+kernel)
def s11d4_17:=s11s 40 [0x4c722faa782301d60186078d1f1300322998812b4350079c8d864e34c00508bb310130d1f515022eb58c90fcc2ef60db4b4ac457100bb1f15b4818a84d687de8dda1090f89f64e4034ed23761938128162c08934a165003021176004c64c9ad1bb42141f134a1e5009821e7d3]
set_option maxHeartbeats 0 in
theorem s11l4_17:s11L4 s11d4_17:=s11g4 (s11h 10 115 [0x67f0fc261f884c26731feb]) (by decide+kernel)
def s11d4_18:=s11s 40 [0x65cd32698e99f66c44dcd32719639800e76627a728d62694a0a0063c22ec0e4b13b540144d62142db61899a50205400d3045d80015a68f899e49822e85c4dd84d62189979816352a784391bc9181e166202838fa2fb10079c8fa60419a6002845d989e10b001a081029d1]
set_option maxHeartbeats 0 in
theorem s11l4_18:s11L4 s11d4_18:=s11g4 (s11h 12 118 [0x584c661319e7f1c3f119e7f1]) (by decide+kernel)
def s11d4_19:=s11s 40 [0x102c98a2c4246860993185880468fc1897a56112218738f43ed0860f492316b124784398487c2ce3d0fb421474c51eab8cf0f96e8ae20d2d858b1492a2010c29f4530b16968f893a112f9956b726a91a0469c8da10caac4a1d30e261009f270500d6a8ccf7665482d1726b48c4cf64107c1dacd233473004b6ac4f1ab07d3]
set_option maxHeartbeats 0 in
theorem s11l4_19:s11L4 s11d4_19:=s11g4 (s11h 4 120 [0xc9e4c66b]) (by decide+kernel)
def s11d4_20:=s11s 40 [0x1a1a66112a602e668f899640483de81d68db03021916263dec0eb632c01043e9110687ecf89840a4c46c434c10c8a17602c668f89de1914ccb7d1b10282c4e624bc82011a4e06722102978d31b8c8d145c81567f843d273912c8b84bad76087a330445628f8998a8845dae49211c79a46c7c50f1034ea1cb28c02487cb]
set_option maxHeartbeats 0 in
theorem s11l4_20:s11L4 s11d4_20:=s11g4 (s11h 5 100 [0xe67bfefe7f1]) (by decide+kernel)
def s11d4_21:=s11s 40 [0x16fa1f9a3a207ed898c98102e610f8542ad8bd809931a140b723609038315d3450f898699f1a1b24164c4e589e2b8e204c4d1954b988c6c4c25d95205626156b0c4021753f22b1ab34ef43f143612608a1f81880b76264e651a31994cc5dc11a3e4e354762729ce29868f936911d956a363aec19504a30602699a1fb5b]
set_option maxHeartbeats 0 in
theorem s11l4_21:s11L4 s11d4_21:=s11g4 (s11h 14 116 [0x49b4c07d007d007c007c007b126d301ec01ec01e801e81]) (by decide+kernel)
def s11d4_22:=s11s 40 [0x8141487c4c4c508346451b46755a79a0f8a1eb1e2183966026040b2630b100921f8331347897a5611221872df43c40a0b0e32255898b08372243e165be878814151c2d4645571be1f111ba8bc619146790405438a0b15c8e05a8268a20405f1f2b1b63f1b22f111ae834308140869f45cb7d0fcc9b10907ecf89875e44f]
set_option maxHeartbeats 0 in
theorem s11l4_22:s11L4 s11d4_22:=s11g4 (s11h 0 84 [0]) (by decide+kernel)
def s11d4_23:=s11s 40 [0x10c09f155917485c405bb63e1dafc35e87c7544e5396bd48e525c904c204e52a8265855a5650495a31a140b7436515163f0304a7415ac4c2e4a30bc45989b5d94487c5c7185f31968ca8ac2ad6188042ea7e453bd0fc51b1016ec265150409f8188a82626326126e951e2481027c9c7083e088ad71f136ab108b9c5a0a0a45b,0x3a8e746a2]
set_option maxHeartbeats 0 in
theorem s11l4_23:s11L4 s11d4_23:=s11g4 (s11h 5 122 [0x1603f003f0131]) (by decide+kernel)
def s11d4_24:=s11s 40 [0x2d3e424d1f1e61f39323c4bcb3169ee12683c25d9509338d607042ead142acc7cc205d4f8aa7a84f09304e143cc25d958f1446945d3a54126a0f34091c4022313e2a9de1b683f109340d086da0f0936055a8e16ed86c5468553016e8140d31045e7c1c57477d2f1de1cf886c1408a8aea23b523ad1647e223a4571034e3027d5,0xe4c8f12f0816]
set_option maxHeartbeats 0 in
theorem s11l4_24:s11L4 s11d4_24:=s11g4 (s11h 1 126 [1]) (by decide+kernel)
def s11d4_25:=s11s 40 [0x1f0f20e24145ed8e62e8f9030bcb4d29bc1c10fc46405878ff32a8da19688278d8a7c117c485958fd45c1760c7c54accc5d1f1f60bc13c081469c463e523dd2b04f15326d089cbc22d4cc125c0136a330c7354142787c4c20bab260071f1308d1434b7b1744d5622e113f50e410c386149c44c235a569f67268f8f50ff612f79,0x3f49b52b11908d43c35ca705fa4]
set_option maxHeartbeats 0 in
theorem s11l4_25:s11L4 s11d4_25:=s11g4 (s11h 3 127 [0x1871]) (by decide+kernel)
def s11d4_26:=s11s 40 [0x864aa09c483e4e43c3e11a43d24f0fd22d4572022aa7823503d1b6439190d65642c13071e960246f607a44859568f42e312e0908270a34ec1cad5c1a904e14224235838d48262a3d2c46108d607a5470fd22d68e4251725561e08d60e3d2b98ac81175628c2c54235a04d143f463a12550cb8f854106ac83e265668f26d08d6b,0x1c251c295b]
set_option maxHeartbeats 0 in
theorem s11l4_26:s11L4 s11d4_26:=s11g4 (s11h 7 94 [0x80006800670066006c17d]) (by decide+kernel)
def s11d4_27:=s11s 40 [0xc389812e3f054ff14ca9cb8645a087ad71f03dd99520b4bb66865ac898ddb2d351370ccab64844095864762d6830f06b843e1691bd952b145cf1850f6833059808d50d70830f98f816743c48d56172878214c9f80d541e7dad943820c41e7c5434ce550f34d2c8b8b3915993c3551c52b2c922272a83c2dc30a69f0730f2b96b,0x28229854]
set_option maxHeartbeats 0 in
theorem s11l4_27:s11L4 s11d4_27:=s11g4 (s11h 3 128 [0x9c9591]) (by decide+kernel)
def s11d4_28:=s11s 40 [0x3bb0bb735011b85dac4334c96810e9b85cc156c48ca8e0a45d81214e762a622a38558c4b1a8d2192f22a17855b0ed9e16ec5468553016e8180d322f60e22a34ec05b9826c32aa2ba970b94785f8b3a270b76c18f8395da0b3850a27b4242ca98aa171897048413851a760e732e0d48270a112a30c4d69872dd25ed065c7d5]
set_option maxHeartbeats 0 in
theorem s11l4_28:s11L4 s11d4_28:=s11g4 (s11h 3 128 [0x132f2b]) (by decide+kernel)
def s11d4_29:=s11s 40 [0x1b64de47c7ab1170108924f855b5c23583ace840f73e5647437a461839e618cb01040f73e156d5c8c1d1cc22aa166e6fbacd87748c30eda699923b0f3010465540482cd6233599082367ccc8d876098782300950872446cf996d30ed65caf545a3985d843e65dd85db9aca86f48c316da2598261e0bb087ccb68b7]
set_option maxHeartbeats 0 in
theorem s11l4_29:s11L4 s11d4_29:=s11g4 (s11h 0 84 [0]) (by decide+kernel)
def s11d4_30:=s11s 40 [0xafc022e1e28356873a8e9461c57811d61b1035594f814f634e6d1d001e2cab709046df41eec839b2740280f13e1534f1c24e7c4d40c22d3334f3914bc918dd40c27d672423bf04f18b09149fc23c24457d4ea061d893b05acb303560071f26a060dce001c7d0fc2c45cfd51b742275fb6db1b92e9422e15ab6cbb]
set_option maxHeartbeats 0 in
theorem s11l4_30:s11L4 s11d4_30:=s11g4 (s11h 2 130 [0x26b]) (by decide+kernel)
def s11d4_31:=s11s 40 [0x4f878b02a25940c164ca30e0c61c92c3c5057e1168931457309141a69cfa2eb3e750914b944384f2bf18808734d4bb7387c3c50e750afd1e69a61272bf46e543c22cc10e98244f838057345db8fb23a24e1e29792f0f873d04745ac3c52f25a24ac4948927124a1f39b23c0140f13e0e736279c001e27c7]
set_option maxHeartbeats 0 in
theorem s11l4_31:s11L4 s11d4_31:=s11g4 (s11h 1 130 [1]) (by decide+kernel)
def s11d4_32:=s11s 40 [0x8265480c2272156b4687b7692fa5e5246e7f211359470f143e514ba3572868b9a8f64eca08fc9f8ec6e43c5176eb1494ec9e87cfdc5251d1b70f145fc0a4a764ec6edce2b8a889c963e2a3564ea80f141ab15145dba44f281161e27c1c2dd24e44f091281e27c1c2dc305126e51016e526893522926685a1748f6e90fe20f157,0x3c22295421e20080d49888]
set_option maxHeartbeats 0 in
theorem s11l4_32:s11L4 s11d4_32:=s11g4 (s11h 4 132 [0x4c471]) (by decide+kernel)
def s11d4_33:=s11s 40 [0x8be2d308f9395b1f9590bc17e61e55e1209c4573d09955a7088507527115c142087c5720e4a0f00b4a38f898e4ac4bcaa83e0a1603e2ade2116b2a6373a14d43574043ea65447e53c3d16962a70042d09c426aac2c12cc1e17f5542377a3530a38bf8452a4660880cf9394d0ec444128e609dd159e20364e52c73006a64067d3,0x4bb2bb0131b98]
set_option maxHeartbeats 0 in
theorem s11l4_33:s11L4 s11d4_33:=s11g4 (s11h 6 133 [0x3861ffbe331]) (by decide+kernel)
def s11d4_34:=s11s 40 [0xb568b5296da1ca1660208b0f85763310e5625980942c3e150039bd4f89a3aac4bb798f4124aea82a0f04e051f133089ad20f3c1051f0ada1c88f8021c7147c266189ad0e3e1611142c4393ce021c10527115835985095278738358a8c238a1b0800438fc1ac1ad30e087ca560ae7872aa11142d412c57]
set_option maxHeartbeats 0 in
theorem s11l4_34:s11L4 s11d4_34:=s11g4 (s11h 10 134 [0x4c4269fc669fc262131]) (by decide+kernel)
def s11d4_35:=s11s 40 [0x1e5a27077a3f2194c38d8d052c4aa78735178b1589e084e27c54c6d620f147a03ad622e3f2a102565a8ec8e5634187942c3e2a3f24bf652a34609c18d0a801538e3e1b99981326162811297d899ca50254ce2068f12c4cc11d1a2d2c417dce6604e442258aca6812d1383951f5082084e27d5]
set_option maxHeartbeats 0 in
theorem s11l4_35:s11L4 s11d4_35:=s11g4 (s11h 10 84 [0x102300228022c02240230022c022802241]) (by decide+kernel)
def s11d4_36:=s11s 40 [0x18ac66c2a74228a39589660265061e33201c1ca16164e223f22b9e1dd8f8a856a5e5a5259d4f2ca976fb46f95acb1a4b0a4afa5d6ad16a54e7f684b69ae63cc98cba5c7fd3b2d44dd2e1ce835a9aca51e54ce4e587c8cf1d1a2edee8d731e72226e399529526a78704949d1]
set_option maxHeartbeats 0 in
theorem s11l4_36:s11L4 s11d4_36:=s11g4 (s11h 3 141 [0x43fa7f]) (by decide+kernel)
def s11d4_37:=s11s 40 [0x16ad16a5563fe9d9039d06b53900d3b4818a8d9e54da4e6476872c3e2652a8e7d3810659c7c00e8da6062b1908354d1a0ef47e42598099954c68d8d061e63201c1c59c8c658ac6d0460ab4030c2d0e3e000a3cb1f131f950812b27361c9c59c00746d0e507d9]
set_option maxHeartbeats 0 in
theorem s11l4_37:s11L4 s11d4_37:=s11g4 (s11h 8 142 [0x662334fe13198a7f]) (by decide+kernel)
def s11d4_38:=s11s 40 [0x1d3003f053ca69818a52980282c9c142062a3b784ad0d400b19a3e91bca045cf988240eb43c74e9d12b0f42accbcc39530f31c742e3873d8d8d32e315c12051c62c5750b8240c38ae8afa171f9527d8b3511c7fac14a9930e72ce44aa40316156a70e3e038e59898fcb0a5552a35ad64c9e4e30038e94f83404c9b7da37cac79,0x256290d42]
set_option maxHeartbeats 0 in
theorem s11l4_38:s11L4 s11d4_38:=s11g4 (s11h 8 136 [0x9ce7f02440240023c024402401]) (by decide+kernel)
def s11d4_39:=s11s 40 [0x1bf4220c6fb2765ac3eb66111d4595a8cba14ba75d2d5c2e6821e2e895fa4b482d42100e823b384ad0a076d13900d2d12b2c83fd42b15080425685b12ea84014e44ac56d854e14514b32a7fe9d2794b6772529001daa0b2711402568b41329186356bd3a5c69a801f352b394703e4a2569cda3281818a7d9]
set_option maxHeartbeats 0 in
theorem s11l4_39:s11L4 s11d4_39:=s11g4 (s11h 6 146 [0x1d909a4c26b31]) (by decide+kernel)
def s11d4_40:=s11s 40 [0x4b6a3b418795514bf4c96830f333e9938355949e27b504dc232a256b908b29a935b15c8b1e5cd08342d401f828b1ae604c595c8c0b5bcc4a7973813170835c8e4702d401a3f21b4b98ad061ec8c5061e49a16a00b1f82d061efcc5050749e087c34b444751eb6a179e6ff60130f3e087d5]
set_option maxHeartbeats 0 in
theorem s11l4_40:s11L4 s11d4_40:=s11g4 (s11h 21 147 [0x464fca1909a091984ca639fc2633cfe7e73f9f9584d148a7f]) (by decide+kernel)
def s11d4_41:=s11s 40 [0xb30131ae98a9928214e1693021cc30598f4d0429c2d26043a66356dd6ae0687528b5e8ed061ef8c5061e555d7a695c051d003e6c7051e0ff65501535b4a1818ac644dd8a9858f0a6810e9801f82da14c56830f1862830f30d0059a2a618d4cb7845d]
set_option maxHeartbeats 0 in
theorem s11l4_41:s11L4 s11d4_41:=s11g4 (s11h 12 151 [0x948cc948a7f099090984d3f9091]) (by decide+kernel)
def s11d4_42:=s11s 40 [0xe07512be49c905a383a7476d2d74cab82ccc9fea154a3ae8132a5628eb85641706556ed1c1511dd16c51da0c3dd18a0c3cccfa64e70ca5d34ae1948419670b69532a7fe8b728b5a9d2794b71295f4e4e2cd15a5a615001da58fc89d5a7281c3525ca5684484147d5]
set_option maxHeartbeats 0 in
theorem s11l4_42:s11L4 s11d4_42:=s11g4 (s11h 4 153 [0x54de6131]) (by decide+kernel)
def s11d4_43:=s11s 40 [0x4b9c2898b0837230598f4d04b9c2898b08342d583412e722262c20d6672302d4d3292cc04c686ab25352232c245fcc16602608cb09143a58688cb091595fcc0e980d29d6a6a7a5c5831d60d3b065d852ee98a8cbb0a5d9974e021f3129740343a26e1381f15357413712b5d]
set_option maxHeartbeats 0 in
theorem s11l4_43:s11L4 s11d4_43:=s11g4 (s11h 10 154 [0x29894c66531f7fdf5a7f]) (by decide+kernel)
def s11d4_44:=s11s 40 [0x35966452c46d98868b033da92cc04ccaa62064a6366a4d658b7acc87bb052c355b197949774743547dd949461c516888eb0d12559453c51d948227b6155459a28a785cb1b2ea969688a7b1b2e6115adf56d52d0d51f565263e59804614160448465515d72352cc04c68a59b204547e5]
set_option maxHeartbeats 0 in
theorem s11l4_44:s11L4 s11d4_44:=s11g4 (s11h 10 114 [0x5080500050004f804f004f0042004e804e0b]) (by decide+kernel)
def s11d4_45:=s11s 40 [0x1a140b743a515163f0a6068ea3cb0c85859809815ac0d3f8c056b034dd32a4fa854e8efc94d88f9a3a1725186892aca7051d94820ff6155459c2fc5c4e05cb1afe432d2d0a12cc544956511d1476a5a4d25f50eaa2ce142e4475869ac87bb12f6c58f616602655534a6b2c5bd14b087d5]
set_option maxHeartbeats 0 in
theorem s11l4_45:s11L4 s11d4_45:=s11g4 (s11h 10 159 [0xa400a40c4cf91028c0288102881]) (by decide+kernel)
def s11d4_46:=s11s 40 [0x3a96c87850a6225da5a187c267980bb3153ce051f13a5d91d301ce85a006163f07d8adb461c21d300189c0d41d260d350ab60d1b1c2d8e12098d0ab41a3470b47094b4b301302c5821bd180b16086b8633d1533168d50f343a5477a27168a8b1f857ea1ea930292fe36842824a7e5]
set_option maxHeartbeats 0 in
theorem s11l4_46:s11L4 s11d4_46:=s11g4 (s11h 3 138 [0x53025c1]) (by decide+kernel)
def s11d4_47:=s11s 40 [0x15888f00a8b1f4370abb428a8badcfa4044a1e43c01661c113ca1f6903150ffd3628a1af92a2c7c8601a7683b50d803ab2c7c4c82d02281172964154a043f923818d4acea6723d11e0068551f073a94080d370f43e624be4c3a0f2190971a1c35d2002baa5e6141f3d3987b48bce05c0f871db17da0ff57]
set_option maxHeartbeats 0 in
theorem s11l4_47:s11L4 s11d4_47:=s11g4 (s11h 4 152 [0x10290e1]) (by decide+kernel)
def s11d4_48:=s11s 40 [0x76d5a26fd91df48fe0970e7220b1ad474d5c876c4f1379dc0f8387390eda5bc0e59c35bc8f94d043c3b6820b9c83fdf481db2c82a99c87da98d475c4dc450fec56839d0e88a82ec7c54ac7d23e62c3e0876d1396ed0fec81ce18a8ea3bce4086972a1f6916ffa22d2062a2dfb846c82d0f3fd615480547c7]
set_option maxHeartbeats 0 in
theorem s11l4_48:s11L4 s11d4_48:=s11g4 (s11h 2 116 [0x2401]) (by decide+kernel)
def s11d4_49:=s11s 40 [0x1338ca0f300b81f074c5ba847d0483042824f4c22e95da27e45895da2785aac456e1930e1502c0f8f959910bd32e2be3e4a9fe4f309fa9582279cb8c4ad3fdf2012e1a3a8f6880eb12b71744f345c1ec9d98f0f4f3a707c4c82c7fd0e2a8e9e11565482d1d74aa9e70a65d34ae3b7a3e5232e852e8f1ff1db6d]
set_option maxHeartbeats 0 in
theorem s11l4_49:s11L4 s11d4_49:=s11g4 (s11h 1 120 [1]) (by decide+kernel)
def s11d4_50:=s11s 40 [0x2a713cc020ff3e1dc8c0f82ec28fc14315968630598f960963071ff676635c8547a4c08758c1609c0a3f0662a8f2954ac5141307a4e14b30e3e81a143ed7060e18acb43182cc04b185da18c0261e92c6161cec6884a8e10eb185da44c3b8ea0f04e051f831f95598aa1f69030ee3647843a6e47cb]
set_option maxHeartbeats 0 in
theorem s11l4_50:s11L4 s11d4_50:=s11g4 (s11h 4 165 [0xe2131]) (by decide+kernel)
def s11d4_51:=s11s 40 [0x1772dd4bccc8f5c9d142c8452f32e3738b9680b70f943f1285a17cc156a2c68462a3e0e34e3f28bae49447cca8bc2ad068c8f04ab4292706043f228f89b92b847223150ed41b0481c0a4e06aea570bf6f34d664c622e812875ea73234481450941194bfe40e95884e3460851f81dadca1538c147c4d71d0f47f04a3987234f]
set_option maxHeartbeats 0 in
theorem s11l4_51:s11L4 s11d4_51:=s11g4 (s11h 10 139 [0xe029c0298024402940244029c1029c1]) (by decide+kernel)
def s11d4_52:=s11s 40 [0x4c94123422f49ab408540e10b7439890ae917a1f35282ba4268b8d393ca3e69c3d74a94715d1814bcd28dc2dd057432d0e5a510e5ee91ee5a1f0b749a30bf44d09441ee82fd470d348343cac49705c19535bec8e973972a0f2a9e0c3ccfa04395a394a4cea4cd865a0e395a1ca5b202dc2850f2dd139435fe257]
set_option maxHeartbeats 0 in
theorem s11l4_52:s11L4 s11d4_52:=s11g4 (s11h 1 128 [11]) (by decide+kernel)
def s11d4_53:=s11s 20 [0x138a379c349c10ab43e6fc5d1751895342ad4351f37a3f3767b3723f36e7736a1f0f30f541e2a7b98cc33610a7c5cd99ecd88fcd79dcd687cb0c5251d0b77334f]
set_option maxHeartbeats 0 in
theorem s11l4_53:s11L4 s11d4_53:=s11g4 (s11h 0 84 [0]) (by decide+kernel)
def s11_d_4:=(((((s11d4_0++(s11d4_1++s11d4_2))++(s11d4_3++(s11d4_4++s11d4_5)))++((s11d4_6++(s11d4_7++s11d4_8))++((s11d4_9++s11d4_10)++(s11d4_11++s11d4_12))))++(((s11d4_13++(s11d4_14++s11d4_15))++((s11d4_16++s11d4_17)++(s11d4_18++s11d4_19)))++((s11d4_20++(s11d4_21++s11d4_22))++((s11d4_23++s11d4_24)++(s11d4_25++s11d4_26)))))++((((s11d4_27++(s11d4_28++s11d4_29))++(s11d4_30++(s11d4_31++s11d4_32)))++((s11d4_33++(s11d4_34++s11d4_35))++((s11d4_36++s11d4_37)++(s11d4_38++s11d4_39))))++(((s11d4_40++(s11d4_41++s11d4_42))++((s11d4_43++s11d4_44)++(s11d4_45++s11d4_46)))++((s11d4_47++(s11d4_48++s11d4_49))++((s11d4_50++s11d4_51)++(s11d4_52++s11d4_53))))))
theorem s11_l_4:s11L4 s11_d_4:=(LA (LA (LA (LA (LA s11l4_0 (LA s11l4_1 s11l4_2)) (LA s11l4_3 (LA s11l4_4 s11l4_5))) (LA (LA s11l4_6 (LA s11l4_7 s11l4_8)) (LA (LA s11l4_9 s11l4_10) (LA s11l4_11 s11l4_12)))) (LA (LA (LA s11l4_13 (LA s11l4_14 s11l4_15)) (LA (LA s11l4_16 s11l4_17) (LA s11l4_18 s11l4_19))) (LA (LA s11l4_20 (LA s11l4_21 s11l4_22)) (LA (LA s11l4_23 s11l4_24) (LA s11l4_25 s11l4_26))))) (LA (LA (LA (LA s11l4_27 (LA s11l4_28 s11l4_29)) (LA s11l4_30 (LA s11l4_31 s11l4_32))) (LA (LA s11l4_33 (LA s11l4_34 s11l4_35)) (LA (LA s11l4_36 s11l4_37) (LA s11l4_38 s11l4_39)))) (LA (LA (LA s11l4_40 (LA s11l4_41 s11l4_42)) (LA (LA s11l4_43 s11l4_44) (LA s11l4_45 s11l4_46))) (LA (LA s11l4_47 (LA s11l4_48 s11l4_49)) (LA (LA s11l4_50 s11l4_51) (LA s11l4_52 s11l4_53))))))
def s11_x_4:=toC256 s11_d_4
abbrev s11L5:=LevelN true s11_T 5
theorem s11g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s11_T 4 81 0x3fff 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s11_PM s11_QM s11_C16 s11_x_4 Wp hs=true):s11L5 Wp:=levelStep_fast (nx:=s11_x_4) hs s11_cfg s11_l_4 rfl h
def s11d5_0:=s11s 40 [0x1219598f18146da8b1b3afaa099d44abc81b5349e8c60a60055e1c18f9ab85d84b905e9748ff6105d9ae87efaa099d18c00dac80cdcb7ebc20dc842f42743103e6a093e19727a2028093e10a3064044f630666a0944ae33b5920107d]
set_option maxHeartbeats 0 in
theorem s11l5_0:s11L5 s11d5_0:=s11g5 (s11h 50 84 [0x5d8aec547dbf7dfbf5ffb5d8aec7b4eec13cffef87fef97eab71b75fbfcba3de2e32fd2eefd]) (by decide+kernel)
def s11d5_1:=s11s 40 [0x8d302c6cb9463650c5cd9853a0b6a6e086302c629977ce616ef93504cb8c14d99857be4f401e65ec24e1def0b1aaed801a6cdb045d6f0265cd0f6006366113d1631ccb852a6e087297163654ec58816c28c6cc5cc34c0c735e0c29a7f5]
set_option maxHeartbeats 0 in
theorem s11l5_1:s11L5 s11d5_1:=s11g5 (s11h 91 92 [0x3bfd7f199aec26ba331894da5fe3e3109ae94c6683e316897f8f8c7b19bcd762329a4c6b68ff4f8d6334ff45bf8f45bf88fbf8cc62336fed45fa2b5df71fa4d6bebb15a42ba2bb]) (by decide+kernel)
def s11d5_2:=s11s 40 [0x46861a5f209550f8004ab8618447a12eba9d8a902ca34e99688b28e6a82a29b8b1ae65df3e44dc58d573451b335f4dd02d134ee16ef113d425d3d40762d3ec2dd11af20287d3a6584591ffc2bce96ee6a05447e14298af26e2c64f825ccbe4bc97824f945d8b19a5f]
set_option maxHeartbeats 0 in
theorem s11l5_2:s11L5 s11d5_2:=s11g5 (s11h 87 92 [0x301ec601e801e85d180f200f274ba67dbd84fb4d01dc4fc690c07623f01e05d01c4180f000e634e71f01a849aed9f4cfb3ed614987bed340770690d92180ec080ea2efbe03a0ba037003a8301d0680e647c7bfd7f01a81]) (by decide+kernel)
def s11d5_3:=s11s 40 [0x2668fc2f4c2bdcec7f61272bc217a516b0bd0038fb37391f85e852a5eb9a8e6e9bae79463e708d4de412ab2e6c28e13626e80a34ee830d6eb9a3fc4186b77371f853addf3984dc10a65cc25e00f32f61272dde0008da852ade116a2980030c954f8bb6f82901867d7]
set_option maxHeartbeats 0 in
theorem s11l5_3:s11L5 s11d5_3:=s11g5 (s11h 69 123 [0x4cbb14cbbed3521b461315d5db7b4d49bb4c90c67309ae8c783fd8cd763d29f45763e15d137e5d15d]) (by decide+kernel)
def s11d5_4:=s11s 40 [0x1cd5c256844842ca9ea87a88a09d505452f04c78608c6adcf4af04a785e8c147d5b499a97803cc7b9da5e094f0031ab7800232d04c7bf1801cb585eb9ca27251202f5c21444904e3a02f762143ca23e23a40a120bdc497860a7651417ad861f56e7a3f0a720bd16d6f]
set_option maxHeartbeats 0 in
theorem s11l5_4:s11L5 s11d5_4:=s11g5 (s11h 55 131 [0x358c5a34877309aeccc63da4ca637984ce6d129c4c7bd594ce635b453e315aedbdf69a34862bb]) (by decide+kernel)
def s11d5_5:=s11s 40 [0xba29d9d149cf473f49cd49cb45774f411263c25719d10540af4ac8c9182402f49096ae89f1d709b11f40518f74989029d3ef3cc25849c9f7800233a14a9f8434a874628131e30532b3cc04a78018d5bc001196821c2ca7cf]
set_option maxHeartbeats 0 in
theorem s11l5_5:s11L5 s11d5_5:=s11g5 (s11h 60 144 [0x4c8bb5daec09810fd812e012c2efb5daec095177dab7efb68d218c3e04a0bbe97e975da43eeb0b01240c0933a0499d02481]) (by decide+kernel)
def s11d5_6:=s11s 40 [0x26746300066d431d053524111f851a3d241b2ce930a0b78fb5040d5d24e828f41304659dfcc0e96b5e54ac7dcb431e5edcaca77f546b463c892e9a3d04cea26206d481d970dd8152b1f352444e8f6054187cd490f6a3d0102a1f35243969e824ea24408510620012d7d]
set_option maxHeartbeats 0 in
theorem s11l5_6:s11L5 s11d5_6:=s11g5 (s11h 53 154 [0xcd3bad76e56472656446613698dcda6f34fafdc576e3eeb4984c66253b9fb894c26b4f884c4263d8aed77dab7]) (by decide+kernel)
def s11d5_7:=s11s 40 [0x3e31d546d489cbd0a16620cda983a1928bd28e36a830fd8ba1ed66a0aa0c3f2a3da8f413951829d89865a00f543f2ad872c3281ae6d412d5015061fb11cb47a087543f2b3a68f413559031d8846b2d0559cafea8d68c78647a099d18c1d51b9082f4135578316c410672af2a0519f1c8223f0c7d5]
set_option maxHeartbeats 0 in
theorem s11l5_7:s11L5 s11d5_7:=s11g5 (s11h 80 173 [0x14253f03284fc0cc00cb00ca00bc00b300c900c83dc0c800c700c6177df03140318031402e42fe0611d0310030c77e818401820182017e0180740bf00be2bf816a01762e817a599f7c40ba040bc00bb00ba29c817208170016e2d7816c016e53902d8405a85c0b500b403fcfe058805980590058813afe0589efd7f02c01]) (by decide+kernel)
def s11d5_8:=s11s 40 [0x16bd45eaeb8fc63c627a08be3db593d1b31487c119e62a0c3eadc30de6821f82a8aebe743476a8bd5d51f801b343e099dacdc9e376a04187ce41234aa1e2f8e5844f46cd3e44e2ecf0e726b0b9d408ec472cb9800438fc9ac2ec754087dccea87e098393515d84af29ebd51b34ea06867d]
set_option maxHeartbeats 0 in
theorem s11l5_8:s11L5 s11d5_8:=s11g5 (s11h 118 190 [0x5803140350a323035403506bce3e9a9481a62c967d30669c8e9860670069020668b2594c69b925c0d219ca7c0d100d016cb492e6f833665acb7f1372e0620c5d80c2391745fa06701303406b3afe94819e07f6d34e40d000cf13fb791ff6fd3903347120671dfdbceb65cc819a3a9b929974f2f9ee19b4ea7930324031c03001,0xc980c8124818e01ac2e81a6018c701aa409a121f03]) (by decide+kernel)
def s11d5_9:=s11s 40 [0x1b282069ffc97f867427d5c8224e56e33b0032b578dccc63a201355209179241369e84eb24dc9604f6e2e47f2124bee27d9146809b9208bd9e11fd41cf404bcefa7ab9e88144d5f3ba3f3b1444481a512fa83029ea022757ced86971fd41395ecec8fcabea203e675d3d1b34f9138c7b]
set_option maxHeartbeats 0 in
theorem s11l5_9:s11L5 s11d5_9:=s11g5 (s11h 29 202 [0x22e06b806c0b5ec06c19cb81ae74b81ae3369cb474c303308f35246c331]) (by decide+kernel)
def s11d5_10:=s11s 40 [0x122b3bf981d2d6bc20dc842f4255972b30232cefe6074b5a2e6c0eb24c16602675131036a5aac207604ab2e2bb02b3352075120ad63b599025305d6ae4b39940ea4255ac920af753594720304889d9cc018cd4f1263a0203352481ec76004eb3510124c76340207f5]
set_option maxHeartbeats 0 in
theorem s11l5_10:s11L5 s11d5_10:=s11g5 (s11h 28 156 [0x3a070806d0070006f85fa070006f806b9d03782e06f006d0c06e806c806e006d806e006d806d006b806c806c8331]) (by decide+kernel)
def s11d5_11:=s11s 40 [0x22e32f0937246861f1988b8cbc21dc012347cce127a2202b535a12e41126aa1992ea21f23d10b24dcaeda2eca7a1dec0d963bb9a04ece66e42c4933a4c282de5eb820dc9d997a112499d32744134f763722d2a24206c5c105610458a2ace884b06d49335b815ea16602608c90ac7dd]
set_option maxHeartbeats 0 in
theorem s11l5_11:s11L5 s11d5_11:=s11g5 (s11h 19 225 [0x26d18fbfc2131ed926b3669f4b897]) (by decide+kernel)
def s11d5_12:=s11s 40 [0x1305f600997083e8898cb872a049a6e2081d977454dc12845c807c2e0944ae33620a815e8ef6c9901b3c0dccc636201123f26b918276219367713ec920244dee27d9130808dc12895c66c41502bd1923a1a77318d880448fc9b04ec4326cee1a5f]
set_option maxHeartbeats 0 in
theorem s11l5_12:s11L5 s11d5_12:=s11g5 (s11h 26 228 [0xcb9bdcc27d2e2472af3ad6b3ce5c4949cd63198ac8251]) (by decide+kernel)
def s11d5_13:=s11s 40 [0x2ed4205249dbc24d7101b28d2689081034124d14f90981151f9f29082575bcf181771f955a114884dff124be613e09732f90425e1d6808bec0227a0907252623e20132f72121f055997fc378898cb872a049a6e2e6ab887cdacc47c12845c65eb3277]
set_option maxHeartbeats 0 in
theorem s11l5_13:s11L5 s11d5_13:=s11g5 (s11h 68 234 [0x6603c04293899b81f001dc14e266e07999fb6648bd931cf80f2380f7177df03d85d99f01ee01ec0b78b9b97e97ef99b5eb980f516bfb80f500f400f43b1303cc03c81]) (by decide+kernel)
def s11d5_14:=s11s 40 [0xa6b25b9188fcc3c89186a76093e31002dee0bef98c0325704cb8c27f66c23581fa49ab5795ddc27c6300486cc23517c80cb4c132e2b649931d405cc9046e6e27d924026e0893c0c9c9b84904267a7ca640b78fcb6489115aee7940f1bf]
set_option maxHeartbeats 0 in
theorem s11l5_14:s11L5 s11d5_14:=s11g5 (s11h 48 237 [0xddd73f7ee66e1fae81f62f7e07d89f03e85af4fb01f412caba3f3607c89fcfc07c9d2e5a53f9ff9308fb64876]) (by decide+kernel)
def s11d5_15:=s11s 40 [0x49d1d3f3e227bc7e15e11697f84f845a048b25bcf682111ff8608fc4089ec008b5bcf587e482bdabac9013b24136dc85784fa5f5920060a3bf0a7920c1287cade126b86ca7c95d6e136197a3023f2290cb79e90fc5cc332ebba5b82532600b818f8bb248018eb79e71f948a06a927b]
set_option maxHeartbeats 0 in
theorem s11l5_15:s11L5 s11d5_15:=s11g5 (s11h 22 84 [0x64c07e8c980fc0bf4bb26181c601c672616]) (by decide+kernel)
def s11d5_16:=s11s 40 [0x2e27d9240088dee33ac94020283e6a1de81b28f8b4921c7cbcfc8fc424ee3827d773ee3f2294dd8021c7cb9478fc22f4bad1d922cb4c00e647ccc92c47602e0e3e2e49626f70be14a1c6af9f51ff42ece122153eae7cc7e482153b18c937049f00b7b89f1858a9b982bd3121c7caf4044f49078a3a39f]
set_option maxHeartbeats 0 in
theorem s11l5_16:s11L5 s11d5_16:=s11g5 (s11h 33 254 [0x9fef745c55c94f8dc263315f0f3f04c6295f66e0fa1e1ae]) (by decide+kernel)
def s11d5_17:=s11s 40 [0x4e2dcb5550081d570045a69b965000500f972d30fc255972032ec877010251f33d85dce249ace40606326677052ae00a051b9660251209563c25719d10540e3419d40af47bd24c98fd5df6036b29871b9a0c3c49801719d1334f5928040087f5]
set_option maxHeartbeats 0 in
theorem s11l5_17:s11L5 s11d5_17:=s11g5 (s11h 84 260 [0xeee9894c76626257dd7309e4c5364fb3ecfa79c7ef9d4c7ab3a9897a9a2e25d2753e97eafa5c5ba25fa2e6569359a7cacafa5d661a8982bd1398f7a5c667312fd2ebe47ab]) (by decide+kernel)
def s11d5_18:=s11s 40 [0x2d124000ef4120c54000d9434d9245849d711a45b2002068248b68f9f29002574dec071abe7f409381b71f8849001b55bcfd8fff207495f41400f32f612726e2e6c26f55c00aab66789f2cc04c09565c64ab80809bb03c8fa42ee82801e55e05877]
set_option maxHeartbeats 0 in
theorem s11l5_18:s11L5 s11d5_18:=s11g5 (s11h 52 287 [0x1da4d3d3efe69924f96767ddbe9fb9cf3fcc8488e998e95ce42593b70e4e75cf1258ec88fbc4257f3933d9737293392b]) (by decide+kernel)
def s11d5_19:=s11s 40 [0xb30128904ab1e12b8c7ba4a564648c12025e48215abb89f0e3419d30af7490fce126577052949810e6142ca2412ac7d64648c12025e48632bb82940874c48f87dc1574fd008fc124ffa7c62dee2524f9844c502978069947dc1ec9767d]
set_option maxHeartbeats 0 in
theorem s11l5_19:s11L5 s11d5_19:=s11g5 (s11h 64 287 [0x2663026407c3e09881f60fb026007db83e09780971c1f6e0f825a02583320f82560c3ec0958095034304a45efc6094030f824e0c12703ebb6d78edc1f187979604940490048c1]) (by decide+kernel)
def s11d5_20:=s11s 40 [0xe357b24809b9c2414e7cac5b5926e49215011281c623d2cc04c09565c675932036b298709373713ec920604dc3bd03651f16924cb8818a4fd028fc42506d452dd77c7e55684529b82accbfe40e94bd80265d22ec227b7060a3e2e4a80d0c9185242bd8a5f]
set_option maxHeartbeats 0 in
theorem s11l5_20:s11L5 s11d5_20:=s11g5 (s11h 48 295 [0x604d804cc1182642ef5e098883d323bd412d16704b0487604d4190904d4e6159c1300134012f01340bf412e0544a619704ac1]) (by decide+kernel)
def s11d5_21:=s11s 40 [0xac9007353d0ef40d926c2069fa0f1fb648bba0d1f8427a59a3812ab2db3ac9065a2fb8d8a1f07922ccbb22dce050b564b23e922ccbdc4fb22c501370ef40d94f92b8c5bd058fc4256e13e317637228243f1736137b255c6114796e59809812acb8c9972eb189ddc0a75f]
set_option maxHeartbeats 0 in
theorem s11l5_21:s11L5 s11d5_21:=s11g5 (s11h 22 258 [0x9e009c9c09c009d8c09d809e0cc09d809d009d009c8d9c13807604dc04dc1]) (by decide+kernel)
def s11d5_22:=s11s 40 [0x644193016f432285c7e5d65117877a5b3859a5a029b6090d95a00957162d2a6cb3470255a5857d0aa8556cfcaad0126c6c82558d95eb0654932b6012ac368093a36101999274b6ac3bd3e486379c2410a7cac2bf820e155a5fc103fd37388191f4f4263f38113de09b9c4100fa7a110fcb302555d2415e39a7ed]
set_option maxHeartbeats 0 in
theorem s11l5_22:s11L5 s11d5_22:=s11g5 (s11h 33 317 [0x99bb0994c58a613159b04c585b8f55c93365a484fb6292c52724a61]) (by decide+kernel)
def s11d5_23:=s11s 40 [0x48c0d0f869940e33e1ec3e26f713e1c6afac8c1d2372cc04c09565c67438d4482bdadac900bd0ad606984db1d0ef60b4b37fa52d649d351db26309412a7c6cf9c923b610251f33ac45d7013b0ef948244fa9f74d1f8494bd3e71f8f9912a1f4324602f85c92287c3c2fd92de87450dbf]
set_option maxHeartbeats 0 in
theorem s11l5_23:s11L5 s11d5_23:=s11g5 (s11h 42 322 [0x5bed8a4887d65e593c8b30cd67ea84c426e644dfb1bf64c5fac8790f8bb266]) (by decide+kernel)
def s11d5_24:=s11s 40 [0x5c2fa43871abc98412187ff89403e4e093e89102dc5cd2e2103a7c6f5926e490553d1bb649baf0abc3bca2090d0a0a06ca02dc923e70e97921836b490d2f41714f282068e1424d32487c38cb31ea2e944a9787184ab1702bd47a028c8fa7a231fa45d844f5040287d3d108fd92300ad5f]
set_option maxHeartbeats 0 in
theorem s11l5_24:s11L5 s11d5_24:=s11g5 (s11h 47 331 [0x4afb67ebb3d67ac13d78f6995f19aed9307d34f87dfc331392298bf4669349853717]) (by decide+kernel)
def s11d5_25:=s11s 40 [0x78d37d84999a209560b4a2e225401034bd1487e8838da73b5280212b7a270fc2bd134e452b77cff9371ef5300eb65c75d06560238c0864d3748d9846d4b29802807cb8c987e12aa617201f17243268dd816ab02d249970ef8086040e8242068e120d943ec081d824206abc00d95f]
set_option maxHeartbeats 0 in
theorem s11l5_25:s11L5 s11d5_25:=s11g5 (s11h 77 219 [0x163016233f02c236309ebc16010cdecf3144a9b9b8a6fa415c015a015b015927f823e01e002bc02ba02b802b602a802a202b402b202b0021c02ae021a02b002ae2605580430ece0aa808580ab00aa80aa008800a986e3cc0a905c14f1bed9302a202a0021e029e0f26]) (by decide+kernel)
def s11d5_26:=s11s 40 [0x655371736137b065c3ac9f2cc04c99717327c2554c2e323e170eb24c04ab2e1b6c12323e331ef607592602559715d60c95a920890f8e42c5821a8957804706890e1025cb72cc050111f2e70628ac7efcf6207096e5aa680895720748747e0224ddd3cb5510881d1f16f2dc940707f3]
set_option maxHeartbeats 0 in
theorem s11l5_26:s11L5 s11d5_26:=s11g5 (s11h 50 221 [0x6e82241b9705c405c00444056845fbd2e0b680ac80b7808880b700b69de82d8702d002d804c164016b016b1264dc0b500b480b100b400b380b300b29c0b29afee05901]) (by decide+kernel)
def s11d5_27:=s11s 40 [0x1660257583e522f41207597c2244ecab49218077a090fda03653eea64c1d456ed22e930169422e9240eba0cadc471825c3eb4301034123eb4208a7cf949812ba6e3ae1c6afa2f1fa8ab047c6746552f10926036ab7a2d1f88ca7ff207495e3dea601d6abb21d777]
set_option maxHeartbeats 0 in
theorem s11l5_27:s11L5 s11d5_27:=s11g5 (s11h 58 291 [0x2ec13905d4e87ed27bf7d9b79e9b17605c405bc3746f40b89c0ba020b800b700a79d3ec17033f17058cf9909105ccce5c17301720e9505c8ce425b397ee6330e73c49605b41]) (by decide+kernel)
def s11d5_28:=s11s 40 [0xeb4f9db8caabdc6055a8e304043f680b14ff44703db05458f973431f84493ed18163e5e8c43f1ef5300eb66c75d06553b2ca60db0481d6911f049d448a91a220411d41f7414f41f545c9eb01ef63c601d6ce8eba1a2a1dba0ca847d]
set_option maxHeartbeats 0 in
theorem s11l5_28:s11L5 s11d5_28:=s11g5 (s11h 57 375 [0x12d2b499093759919e2e2b369bcc26b2ecd3615f664ff96987e5fa2be9712e3d12fd12fd5a2abc5cdfda997ee391e976]) (by decide+kernel)
def s11d5_29:=s11s 40 [0xfcc0e9acd3af196ef1b3c0c975ac43269b96602accb88ca7ff2074a5e12acb9598bfe24d386ca3e2e759970ef47c9beb323e2f70be57a1c697dc4894fd1b8a351f892a0cfadc51d042d119cf6c096d3d0eb1d74519a7c8acf6c3b27a3de9f1d73454bdc55820edc7bd1f12f3db00e77d]
set_option maxHeartbeats 0 in
theorem s11l5_29:s11L5 s11d5_29:=s11g5 (s11h 79 391 [0x19c019b01980975065c25d534832c033403320330032e032c0320031c032a3197520ca06eca5d4ace0ca80ca1ccb383263393320c90625a48326032471bb032203203a9063c06385db706797e97062c0634e2e4a7818d018c334b4fa0c603c5d4e5515418a018b14551062843d]) (by decide+kernel)
def s11d5_30:=s11s 40 [0x122d2252fa394ff4649d8b9ae4098a7f2205ab24bc5cdf23e2de9b9270d98f1a6fb0933344c4012ac7aeebe2d249844c41718f5dd7c40d8a33719710345194dc9081b2e8228fa20e369d45d0ed56ea2a9f10941b54dc2bd134e55684529b88cb0916b32ef9ff3277]
set_option maxHeartbeats 0 in
theorem s11l5_30:s11L5 s11d5_30:=s11g5 (s11h 57 399 [0x69c4c0d30bb4c0d30c864da93ab3fc1a1019d01a4381a528483484a9a33d068c6cdfbc0d100d080d000cf8f6604f033c264afa555567275419d09d56606700668066c066406441]) (by decide+kernel)
def s11d5_31:=s11s 40 [0xca50d8d6e28e8216c97747e28f47e3f6c90088ab51f0b16086b2fd11366eeee1136612e9b9660244cb858a7dc27689534e1129fd881c2c90808d0d372cc04aba059d1285cd0308944de814ba264d38b995ea09bd3e57abca97d1d93e89934e4de91681734895f]
set_option maxHeartbeats 0 in
theorem s11l5_31:s11L5 s11d5_31:=s11g5 (s11h 24 424 [0x26609894c2698466c2334b22b7a884c66996e51]) (by decide+kernel)
def s11d5_32:=s11s 40 [0x3a7f25e091f0959b91194ffe40e97897824fbc5e88ca7ff2074abde604ec3bd03653e4ae5584251b9660251209563c25718f16f4bc3549357713e1c6833a5788cb0917f2448b31b04ab09143a58788cb37f981d2f15588cb09159dfcc0e95b493cc07f9]
set_option maxHeartbeats 0 in
theorem s11l5_32:s11L5 s11d5_32:=s11g5 (s11h 61 430 [0x1b2e5c2f4b9a2a692aeb7099cfa33bf2d3fd2eea53393c2c72478e4e7ee34550e53b3cc68af04f9b87894aee335789cf097f367e6e6]) (by decide+kernel)
def s11d5_33:=s11s 40 [0xda922c7c3d71094f8da84aa5d36c06745a50f884b06d4255974db248f857f25792c8fe90488a4127c4e47e1de81b29f16f4bc9386acc9d2fb8898f10347c674b29ef9c2bc4251a3854bc9084aa719d0af0953e1e48e1517dc0af1053e0f2ab3122cab914dc43ed2b163e2e091e788cfe47cb23cf2450e95f]
set_option maxHeartbeats 0 in
theorem s11l5_33:s11L5 s11d5_33:=s11g5 (s11h 55 170 [0x1c03b84837e037c709606f4ee06f806f4e06dc06d46606d006ccec173019d01bc3970364037203700376037403720370036e036e036c036a036c036a028003683036636706c805ac604d4e03d4e03841e]) (by decide+kernel)
def s11d5_34:=s11s 40 [0x822c4df241367c3a59821a898f701c68a474497d2291da964077a7c5bd2f24e195a209563c5a51f2cc4df10563c95caf09b0e36b4e146f1050e363ced425515f43e9ba9712741b95bbd72c89ba2128fbaaa5c6dcee36a592e3ba3fa43457d24819d0ef43e9ba49971d7416f1dc424b2449d55971e31b577]
set_option maxHeartbeats 0 in
theorem s11l5_34:s11L5 s11d5_34:=s11g5 (s11h 43 449 [0x130ecc4263b3e64c4a84f394d26edbb898cce6c432b12a3399a62568c8b10a4e54cc587519f671]) (by decide+kernel)
def s11d5_35:=s11s 40 [0x1b24fee622f8b4923e6da3e9448e88e10215365c4224a4f4a4d451b44151034130a0b7dc41f493fd1449c33648683c68f842b3612b87c6c3bc9fa4b3081a895c4153e75d5c2924895c127c6647e1de20a824d4a81050d943ab924081a26d882a09350a095c5fb813620a7dd]
set_option maxHeartbeats 0 in
theorem s11l5_35:s11L5 s11d5_35:=s11g5 (s11h 54 455 [0x6edc3c1f5d84f8b456e4cba6a2754f6a6530b737a9e16e5c3b2657ce6bb64c33e09939552df6cb]) (by decide+kernel)
def s11d5_36:=s11s 40 [0x49f6888890d2fa53457f42c808be3c6f64c63f1e37d1490fcb30130ee58bd210aad9240857b5e70fcb301336292ad89b2dc8a4af498c8915ba764c282de4ff463809556c926ba0e1d0d951f24306ce993a20984aa294492090d078d1f08566c2412a7db]
set_option maxHeartbeats 0 in
theorem s11l5_36:s11L5 s11d5_36:=s11g5 (s11h 38 420 [0xe819d81ce01cf11b839c03823039a74bdb9b81cc1dcbc907288729998c838c30c394d8e5970e7]) (by decide+kernel)
def s11d5_37:=s11s 40 [0x16602e8ad924e8f6bda1f858b0437a30598099b20f5385eb6e483d3d0b16086b866c73c89178a761de8f9270a8f95962f9c3a24bcb252c97cd948bbc7d2430658f9d69d6503cc921a077a0b252ba7ceecc9d3d2c48274aa8f923bb4f43bc9006ca3e1ea57a024e0f95921965f]
set_option maxHeartbeats 0 in
theorem s11l5_37:s11L5 s11d5_37:=s11g5 (s11h 35 464 [0x16cb592b65323c65765309b2d853084d34cc269a662c7349b2691]) (by decide+kernel)
def s11d5_38:=s11s 40 [0x531a286a0e9a0ba86ca1f0446aae9958be1b2c6c2ac1123f161b3b90f8558251e1b2a6c1122353f321b22fe6dca6c112674cac8d51eee7585595f99f2488d53d0ef2441b28254c285814482c809297d297502c5043498505901252da2e097c5bdec73c7e2defa41e3f0b1410d16f5f]
set_option maxHeartbeats 0 in
theorem s11l5_38:s11L5 s11d5_38:=s11g5 (s11h 37 356 [0xef9b241dd01de01de01dd01dd181dc01d901db01d801d201bd01da01d61303a40ec933037a7254bc9859926]) (by decide+kernel)
def s11d5_39:=s11s 40 [0x53c8fc28531089a6e91a8f88982487c5d2345f6009211348d65d1ac7718a04299730979e6246b2e91b308da8255c00c6cc217a09970022638fb3a7714ea3f24be2bda7314e23f2477abda6f14da3f51d2f442df282e4497bd3da6b4a6946a946a7420727c9077d339f1da650d95f]
set_option maxHeartbeats 0 in
theorem s11l5_39:s11L5 s11d5_39:=s11g5 (s11h 41 435 [0x64c32e6e0f200f30bbc1f079821141e501e53a0f21d2e0f2032f65cc981c201e301e101e23b07840780197e8dfb]) (by decide+kernel)
def s11d5_40:=s11s 40 [0x27523096a1064227abee950e515f50a3f5f545f714b775b1f9799857d418fcbcc227abea9b979801c7d9d408fcbcc2952f7427eb7a7f1f84daf7109fade9f43f3c27ecbac196e117500a04299730978278cb842f5f54133a31801813ac8c27edab9fa2f9905ed3d8ffe23a11377]
set_option maxHeartbeats 0 in
theorem s11l5_40:s11L5 s11d5_40:=s11g5 (s11h 27 487 [0xed26e0fb74b8f98263358cc26ba3c131eab76]) (by decide+kernel)
def s11d5_41:=s11s 40 [0x2a3c5468fc26dd0504b29e84d8c0993ee6a2c7e90a5e8209957700c7a3d04c78c0996add6c6f30132a7d24f9844c58a97f60995ed4487e082659d5d31f4204caba79e21f09b6e712b33c39a98032c56610265d8bc2e60010e3f26fed616e6026595802811c7c66e0265b95f94f41284b57459d5772080dd12d7d]
set_option maxHeartbeats 0 in
theorem s11l5_41:s11L5 s11d5_41:=s11g5 (s11h 31 491 [0xc902a4dca129cd665e2f07d926f345fa3369b65f826d8a7f86bb]) (by decide+kernel)
def s11d5_42:=s11s 40 [0x152a1d743f3ccb9c6cc2280280a33ed5a22d1dc0020a33e5c8b47e116b709f4ec4020a33e2e6c27d8521044e146875d276083103f2a77e146bda9315221f880b2e71738c1028cfb568e24778c0997089ec6d41467da9c487f20db04c1c9674e106e43757a13a91a126e41e82921329eafd946f]
set_option maxHeartbeats 0 in
theorem s11l5_42:s11L5 s11d5_42:=s11g5 (s11h 46 172 [0x19303ec03e803ec03e603e403ea03e40c1f401f301f201ed01f1060f89c0f69567df7764c0f800f780f800f70307bc07b807b407b007b4183d85595de6dad1]) (by decide+kernel)
def s11d5_43:=s11s 40 [0x1d156b21c7841b8c608ad44058e966a3020c7e54744827a81e9f347414b8c9b86e9042c74f5486327ea6c7f186fd3d1713c14bc9eca328fa6e2e24107957b5323f083e84e8666a202cb845cda9a39c67c9b88093e09970ccd4b9b51314fe440b5579a3dc67c8f41051a23e5ea5c3afbf]
set_option maxHeartbeats 0 in
theorem s11l5_43:s11L5 s11d5_43:=s11g5 (s11h 59 98 [0xff810181010100810000ff881f90b83fc17607f405f02e0fe80be1d2fd4865d9341fc01fb01fc3a0fd0307ec683f427c1f901f817417a01f701f913e32ec0fc00bc890c178060fb829f77]) (by decide+kernel)
def s11d5_44:=s11s 40 [0x4058598099d14a8c3831f6ae4621d12f4404332e3a29b820cc4c6080b2e91869731011b5988f8804cba44ec40656a202c04ce8a5461da8f9af65e8a0a3e70f059596602676530e31e37260ac10108c3b18c15c7610172b29c3819b8c61d1207f5]
set_option maxHeartbeats 0 in
theorem s11l5_44:s11L5 s11d5_44:=s11g5 (s11h 42 512 [0x44c2060dc20a3df0824081c082037081c3708181994c3f081469840834610281021d798cbd4d1052e6e5ce643a949ea60ab323210182f31]) (by decide+kernel)
def s11d5_45:=s11s 40 [0x3e23a5b85cc64fd518aa11ff028c1feb7a9f0fc405809971829b3a49f308995e789f10165ce461c7d9b422e5b8265c0461c7d988b8ffc464fd4e87f18c158f23080b3a91e8a4a8a4687829e9654604ce8c3a7a29518736a2021101d7190c04050fc60c60a7dd]
set_option maxHeartbeats 0 in
theorem s11l5_45:s11L5 s11d5_45:=s11g5 (s11h 72 516 [0xba52f552197608343414213065f83e6b2a4337178b842804183599518428332a1058d084840d461098ccaa7c61090cca8410042204201762e6f0834083089a4fb132e442f4855e97083c229420e020d3a10601058931e2fd9737]) (by decide+kernel)
def s11d5_46:=s11s 40 [0x4cd8620bc9a0dd476099d3841b909d7cb7aad15563f125419f5b8a3a0859ee312da7a20291e8aa92fc6ec9e982a7d23d4952faa78c852330547e3073a7a2029f5233c14be3164af5c8c2828e4640471680b14ff4470bb0971f632a2c7cbd528fc2251f6859578c382bd7611fc60ad5f]
set_option maxHeartbeats 0 in
theorem s11l5_46:s11L5 s11d5_46:=s11g5 (s11h 45 381 [0x10c80fb810c88f2b706797e97085c0860e2fc10c1d0854e2e10b010b810b0ba10a81051d083ce84121b841c1bf17158cbb0b717]) (by decide+kernel)
def s11d5_47:=s11s 40 [0x325e098f0ccd4b9ad79e263911f2c8f188012f04c78666a5cd6bcf20d2f85ae445e099b0ccd4b9b97d790d23b04b99d1314fe440b5579a7c83e3276083103f2a81eb91f3892dc11ae13ab95a8988653a098f0ccd441ad09d4bce106ac5c7222f0c416d0b509d6f]
set_option maxHeartbeats 0 in
theorem s11l5_47:s11L5 s11d5_47:=s11g5 (s11h 55 376 [0x11401130113810f0113010e83308700894618d2194c2231822402230a611109a110010f00fb81108110010e88c2843827c21f0610f0d08740870f7c21b0421a01fe021912607b045c21a021a163]) (by decide+kernel)
def s11d5_48:=s11s 40 [0xb14fb85d84baf42253e3829e8240cb856ae4fd5783e31f88b96e08630799708a00a1b53c8f8255c00c6cfc27c22d0245370a96d4b33afaafea099d54c68c18c00ba8655c133a89883536a3a29e865098ea6083432e3e3a091e3100646f]
set_option maxHeartbeats 0 in
theorem s11l5_48:s11L5 s11d5_48:=s11g5 (s11h 76 377 [0x93046a3046804663045a0464324c9990f5084808c443942313a3fd3e11601148ba13efe87a846037bfdf7c20902260223022f022e2bf844007e210505c22d022b0208022c0228177dfe840e045604541b844a0444043e7be5c22a3dfeb0450106bc114831f]) (by decide+kernel)
def s11d5_49:=s11s 40 [0x183a157a7a703e481f14b42ccbba09d5bd5c8fc27782deadc55a8fc8b53704299730898de13a13ebbab30fc44c65dd8d3710099722709d4767149dab2d717b29c38e4871e10762115a9670106207e54efd3d0dd94d58a5adc304f613a4f69b8b8a93a5e216b9775623f2c95c9e82214147c1225c7d7]
set_option maxHeartbeats 0 in
theorem s11l5_49:s11L5 s11d5_49:=s11g5 (s11h 33 563 [0x23b3a11d090c23b023a135a148c23802390239182380237023602363a99926b3c9fcc9498908d41]) (by decide+kernel)
def s11d5_50:=s11s 40 [0xacd27b43e2e2598f27b2415968ece02e2142978c27b5bd648fc5c429d5f58e3f17130afac51f8b8ce4bc9ec8028fadeb0c7e65a417a9c25f5822afc7e3ca913b38af106929bd5ea024f8641063e9ba7092b04e54e06207ea4efc7951576417aeca179c6ac3106d45c4d252f1394f4c7c333504a0f9367207dd]
set_option maxHeartbeats 0 in
theorem s11l5_50:s11L5 s11d5_50:=s11g5 (s11h 36 572 [0x1218d9353264873db9352184d34426334863098cc47d]) (by decide+kernel)
def s11d5_51:=s11s 40 [0x31000a5a6fe11e1221ba978a5865bd6d8fc37522eeb647e68e82962137ad7458547d384375abad54f8c0a7be1478272aa9b286eca75281ece9a3b052c3103e6a77e1babdad30fbb39457d6885ff1fa48944beb3c906cb23eeca1ba8bc310575484375078620baa4886ea5e5ea9ea0db6a18219b95fd209e93d965f]
set_option maxHeartbeats 0 in
theorem s11l5_51:s11L5 s11d5_51:=s11g5 (s11h 30 380 [0x2611f887608f84c8611f011e88b83fa08d0d90d17487d5d]) (by decide+kernel)
def s11d5_52:=s11s 40 [0x1318d880490fc4e631b1008d1f89cc63a20106209c56623e201603e17e8c71a9b91fd2f42159b0837261686bba90a528f460a76263535a1ae83d69e826301b3a314266399c8251dfd70b1d76d0cdabb5a7ac02197520ed2bd5850f85ca3c2fc6f0dd1928fabadf15ba3f0068e9bac7a022f8a5aa6f]
set_option maxHeartbeats 0 in
theorem s11l5_52:s11L5 s11d5_52:=s11g5 (s11h 29 509 [0x102810c88baa2e10c9defa18bc1158120812001201d5d0cf4c34c998476]) (by decide+kernel)
def s11d5_53:=s11s 40 [0x4e5463800337179218e410672b22b2b9119677f303a482ad0a96d4b33afaafea099d54c68c18c0019b50c741e74159414d4904f410672b202339f0ce848866d435482eeb947e61a8ee4065a608833631e1ede106a6082063e2e456840a41775c61f8220cdae9a47b]
set_option maxHeartbeats 0 in
theorem s11l5_53:s11L5 s11d5_53:=s11g5 (s11h 71 241 [0x944773d094c09487d21289d094009385de7f0fc250024f11709382324a43f0fc24d024c11bc24701ed017a3dfefbfd092c0918e8494049217e849002f617e848e048c1709140910ee7f090c05e807b4090c090808d8ea2ecbb9ff904f2e1]) (by decide+kernel)
def s11d5_54:=s11s 40 [0x272a70535d4987b0c34837261682924f42a5d896732fd17f882732a9c68ec49fdc3096b320235c7a0fd752186ec4139518e0090ec49fd9d08d607e8655a598099d18c1c417978431e2f42a5d896732fd17f882732a9c6841b8bc30c786207f9]
set_option maxHeartbeats 0 in
theorem s11l5_54:s11L5 s11d5_54:=s11g5 (s11h 81 209 [0xc09b85fe1361d09acefa90984f521310130012f0135013481340133812899fc250024317426602650264025e0263025f3a1310130811b8101012781210130012f812c8825e3a12d812e812801289ef848e04b4048c04b8742590aca2e12d8122812d012c812781221eea273fe7f0960095c0944f5212a812a1d0958095409501,0x4dc2ff09b009ac09b]) (by decide+kernel)
def s11d5_55:=s11s 40 [0x32527b29c3831b89050e59b52cd0c6810a72b499d30c4ccb405071d8f39594e1c0cdc401835c8300143dada9e63a59c04d5400c7310439cabb8b181483723a6846a8f4139554d9431e53a941d674a4581aadc959b3a8e2c49320dcbb79062ef7d]
set_option maxHeartbeats 0 in
theorem s11l5_55:s11L5 s11d5_55:=s11g5 (s11h 58 379 [0x58af4bc58f213b813a1efa2e13b93669cfb84b804a60458049404ec2e84806ff09480924f709d8dfe822c0bfb84e8166a1201effa95d5d09cc09c809c409c009bc45c27202480271027005175d5d]) (by decide+kernel)
def s11d5_56:=s11s 40 [0x12272a162cef46386e433587669d482a2c7e54ecd3d0896579307f5892ada844b1d6859c0240e542159b083726ba5e8deb06ec336aee68f4135528a9d2856b3bf18e99aca2ce6507db90b96742fd819219b541f47a59ac9c40ea4aed844ece4139538d9d4850b3106207f5]
set_option maxHeartbeats 0 in
theorem s11l5_56:s11L5 s11d5_56:=s11g5 (s11h 36 632 [0x14c263345c4fd513f54fe52f29a67cb193134654f92e7fa884c67f315a2e972a62a8bc0909bd91]) (by decide+kernel)
def s11d5_57:=s11s 40 [0x8831f5d6579c30c2618d5da47ce4e65740c1082ba78be3da113d587b201e29fae915ce1ff828a3c495833eda8a3b042db91af6303ab57e8ee72afd1cce1889071f080e9b8ec41209cabf8e66104ab5dce6620e6474d8412098eee66620dc904867d]
set_option maxHeartbeats 0 in
theorem s11l5_57:s11L5 s11d5_57:=s11g5 (s11h 73 84 [0x2770274023101f602763b6e109811f8b8210191745d1745dff8500051a051204d40518051205040516051220a28095cedff0a240a1c09a8095c7ffef8498050c1bc28702860285027f3df1bfe13f8141813f8141014081260140013f83a6677eaef7df2e3d]) (by decide+kernel)
def s11d5_58:=s11s 40 [0xe7a76162c10d677a31c04b903e720902c5085059012058a086974a1f7041ab2e954979623b3aed407993e382419d4952c8f900f5424aa5ee082d680ba5178208550b3011056f612eb9102634ec1185a0b11ae8240d0a05ba181a1f3859c594da90113b0142a3814e40f958e5d67d]
set_option maxHeartbeats 0 in
theorem s11l5_58:s11L5 s11d5_58:=s11g5 (s11h 23 155 [0x17b051c304f804f67427a07e09b0e5d3fe99a309e008ec08e41]) (by decide+kernel)
def s11d5_59:=s11s 40 [0xc09e8c14d99813357d7a8fddd482f6bcc7ec16417b5e22bbc1f855b8b175dce642ac124f21b95bcc3a68fb62a553c10baa9dcc3a6c6ca954f042ea40f8ebcf90dcad9048e9a1f04c0b1e8a1660266d82582de4179704baa9d858b0435c31be8c7065ece4b30104bb3aefa39ea0972f1207f9]
set_option maxHeartbeats 0 in
theorem s11l5_59:s11L5 s11d5_59:=s11g5 (s11h 51 172 [0x9c3f1f1d8bb260a340a540a480a540a2c0a440a240a540a480a1c0a5060a500a140a400a3cbfe1498149014981418148014901478141014881478140013f81480147813f013e811a80eb806e83b208cc61]) (by decide+kernel)
def s11d5_60:=s11s 40 [0x48a5819457d808fc24452dd8347e506615f5fe3f9caf083e941801c7d9d7e8fca0c2952f74196e2ce3fc4196e64a1f8214cb982bcf0665c35c7700a05219708d4bde2ae0995002031f35709b08f5775f63f0847a9e899d7ca7dddc7fd084cdc2eebdc7e10a9b1762069ffc6f13309b7d]
set_option maxHeartbeats 0 in
theorem s11l5_60:s11L5 s11d5_60:=s11g5 (s11h 46 89 [0x126e0fb74b8dbed8297177df0a5c092809240fca614b0bbef852c07eb3ff77ef8a4cd9fb9bf764ed9c9]) (by decide+kernel)
def s11d5_61:=s11s 40 [0x42eea3d04cea26206d4a31b373315d34295c98d4d686b87d1009aa8035a8f9c881eb4f41275121446c829002585a584a3bea583a582a3bdaf5e0898ce872a049a7a099d44a1081b5488b91821a1434044847869e941ec4207796f]
set_option maxHeartbeats 0 in
theorem s11l5_61:s11L5 s11d5_61:=s11g5 (s11h 44 664 [0x1275fc426213198a4c42633119af976bb5d8f69dd76bb15df76bbed763da77]) (by decide+kernel)
def s11d5_62:=s11s 40 [0xc3136a5c7cb4744527a093e891020c5bd24f9844c6f0d75c8eda97ac1e1f82675736a78ddd41051f3504878be3d6113d1c3fa8dd6173d41178801c3d67ccd616e3b5043ed6c343fd4897584ec6877f47a127a911fa57889ea3fa1f4420287e9477d04553d98b94ee4d4b6881d17d]
set_option maxHeartbeats 0 in
theorem s11l5_62:s11L5 s11d5_62:=s11g5 (s11h 49 543 [0x14f815411f0a9c0aa4370aa00a9c09006c7c29e183f4fa09092809246c29c1176d170a940a980a986d3ed52142a502a419f0a9008ac0a844cfb3e150015181510730a60370a881]) (by decide+kernel)
def s11d5_63:=s11s 40 [0x234c4c65d22801a4e61822d751012e9ecc47c40265d20f72062e6202352f988f8804cba44345d887830f99ea20f5ebc18b191fea1495ed8b8fcadf522c547d0e1d450fad7811fea199404dd89a7a8184d5f6223f52928afb0f1fe07454f47f4523704c78d4ea6b5834c25e3529ed231a8f8f6110fe96a5c7dd]
set_option maxHeartbeats 0 in
theorem s11l5_63:s11L5 s11d5_63:=s11g5 (s11h 33 681 [0x128bc7309ae8cd75cb529f0ada5c26dca8b64754fb324dfa494f07fb1]) (by decide+kernel)
def s11d5_64:=s11s 40 [0x602011f8a854b6a599d7d57f504ceaa6346d4a31b372102c98c744026aa6863021e9d440272a68533930c4ccb405071b8f38102e4c72a91a10f89a0c900306bab52cd0804d5401a6390c75840272a6a433908d607ea6d1009aabc34ae4106487d7]
set_option maxHeartbeats 0 in
theorem s11l5_64:s11L5 s11d5_64:=s11g5 (s11h 65 686 [0x3df177d6bff75fd26f35f7ef93ebd3233db4ce72faace4ad7dd7fafe4caf04c67efaccec88ccecadbbec8a519914bd8b44ac577ec7df2b223329fbeb19adbdf098ae]) (by decide+kernel)
def s11d5_65:=s11s 40 [0x1e3a6fe0032e24e82d6211bc40068f8cc4bd420755b9743e2c74395c0937373409d5cccd412272a4e6c0cd6d422580816aad024dd2f260feb356859a025aa20a2a3f4a3be822a5eba6064865d4420fa0a150f151e826ce571275100921f8a840b2629d04b9cae4605a880c7ed]
set_option maxHeartbeats 0 in
theorem s11l5_65:s11L5 s11d5_65:=s11g5 (s11h 54 541 [0x5a0059e059c059a0c2cf02ce02cd02cc02c102cb1bdfef82ca3dfec2c01761640deaf6116815f8cf85920548057c33e164015e816301628163815e016301628c15d815d15ffbeffbe5c22002c302c412c50b0c16]) (by decide+kernel)
def s11d5_66:=s11s 40 [0x42997301bc4021c7e4cbdc52763be97a45146ac01ad07d9b49d64203c51f8840a8bc24c22da71b91dc404bb6a126116978db884dc24c27d5f6422c7c7e4ea82a25bf853c4048943e4f1077d2ff09f09f40c14ee214487d5d8e8ffc27c22d02456e13e5dc43450fabb1b0ffc32e13ec0c118b98824b77]
set_option maxHeartbeats 0 in
theorem s11l5_66:s11L5 s11d5_66:=s11g5 (s11h 33 721 [0x135d7d55387c5a756884d675994c686213299cc2623349b2cca62935e7]) (by decide+kernel)
def s11d5_67:=s11s 40 [0x5948fc22cee384bd7764e3f2055d8f8a3e2181cac09352fb9a04e9e610d993996e11239571042e8dc1244970038b1f93585d9e10c4c35c00e487ccc42c4de627c36d2f046b880a5547d3d928ffe0ee20110a9f2f6463f101429b824f805dcc47c42810e2f73e022632e21e9b8265c008187f3]
set_option maxHeartbeats 0 in
theorem s11l5_67:s11L5 s11d5_67:=s11g5 (s11h 21 728 [0x98cc6df19cc73f04c62d5afad7d993e9f]) (by decide+kernel)
def s11d5_68:=s11s 40 [0x5265cc3132ce01f27510102c7822633a1ca81b682c281269e854b6a599d7d57f504ceaa6345d442463c10f9349e8c6006d6830f0862631d2cd0804e55230d279002061fb1988f8804cb9a088ee631d1009caa461a2f200428189f1]
set_option maxHeartbeats 0 in
theorem s11l5_68:s11L5 s11d5_68:=s11g5 (s11h 111 98 [0x42f3017a02f002e902e8017a03fe85de742ee11485da05ea239e85d805e805e60cc2f202f102f002ef02ee02ed02ec02e7006713e0fd0175817501748174017383ffa17381731d1fe17101729d03c4e9703c40b840b902fd0b800b8c05e810b7ce85c405c205c005be37f0b780b740fc2dd13e6e8b85b801e25be16e016d829f,0x2685f4350c2f91a17588b81e21bfa078817505fa17c00bb9d2e17b8dd0bc803c4e85e205ec01e27]) (by decide+kernel)
def s11d5_69:=s11s 40 [0x79221fa0a00799bb0938bb0a96cdf4cb336fa6fe6099b44c54c68c40697300422e9d886cc2059314d9658008047e4cf13e08d30bd070f38102d089830fc9bc10a10f66659a100861f530021e8ecf0852e6862e60043d1b9e10c4c55c024147f3]
set_option maxHeartbeats 0 in
theorem s11l5_69:s11L5 s11d5_69:=s11g5 (s11h 89 761 [0x14cf7f18fbfaa9399aea2736989efed69a5536f88f8c48f7f58ce6932d29e54cc40aaa4bc8cc4e991198918b53e62569e4634c2b4625647bf8c7dfcacae175b7ca4d22b224eb52b36f84edf19dbe348a9e94fdbe36f84edf1272d15d1]) (by decide+kernel)
def s11d5_70:=s11s 40 [0x2cac7e25e40075576f0a1f932b06bd7310592ad436d82c200b1f0ead2800f8b2f684207c45f00cb0c9c09800c04d70c547c2c597e8c70d984bb6a1120197c49bf25cc00e0aea206351bd05003ccdd849c9d9660266c4366102c98a6cb2c00402489d3]
set_option maxHeartbeats 0 in
theorem s11l5_70:s11L5 s11d5_70:=s11g5 (s11h 56 100 [0x43290c2f719353e30c300bfc0ad0ef430a02e302fe0310030902d602b40dc2d902f63bf81e2061006240622060e0c6187830c186a7c30502f510d27d818338310030f1a1870186830c300bcc1]) (by decide+kernel)
def s11d5_71:=s11s 40 [0xfaafb50079cafa6041b350816804c72b793a8848d3e087c401a66a7842973411598758050f084aec0d239803ce56c3271b598d5442471f043e26943022cb5b54ed17c01e65dd2dfb2f49ac422c24e988d1f78be0262ae20fbd1f2d92004569dd80db6f]
set_option maxHeartbeats 0 in
theorem s11l5_71:s11L5 s11d5_71:=s11g5 (s11h 92 787 [0xe9cd2681ac4fe64a50353a966681ad9cb53b98f6e65a7bf31098cfe7d58cec9558ff15ad6b4f8aebb568ba94594266ba8a7c27d8cdd48c563fc66de4a625359a7edf15ac7fa7edf587b09aa557cb0cca6936496a6f32b37e56be4dc94b4c66e59c51]) (by decide+kernel)
def s11d5_72:=s11s 40 [0x345819ec1e16ce831f4cf32c33d3020d93986bec78734a004d845d90999d070f08726662d9be0808171f4df662263930e5606db058581266920061022eaccf32e51870d2e60045d1b9e10c4c35c01a487ccc45cb71e136a00404a09d5]
set_option maxHeartbeats 0 in
theorem s11l5_72:s11L5 s11d5_72:=s11g5 (s11h 113 742 [0x60c34a13e1a48194830d200d1c0d184f8650068a063406880c3430342032703191ad9ed461a08193018c030d000cfc1863e5bf3e2864a0602067420c90b7c33e0619e8180839f1433903380323031707ffc630cec312d4f867406724faa9f18670066c0644066e0c619b06da862c3431f18c866a0c3351a6f2865c04fbd0cb41,0xd0d3c0cb89e9434e13e1a681a18832d2df9e9461a601a2830d080d040cb00ca80c840c7c0c701865606980636069]) (by decide+kernel)
def s11d5_73:=s11s 40 [0x41d062e0039d9a9e9cc5d85540119db36c4d6c3ef616db2e5b2a10456ccc36c205831310c0b0840a9712f5001d55cc43c2a37997981635080ad65c77d0454b70b900cb8ec8ee206fdb528520078a821916f41c3ce040b4226353017939a431e10a4c65d22e566262cbe4605a80107e7]
set_option maxHeartbeats 0 in
theorem s11l5_73:s11L5 s11d5_73:=s11g5 (s11h 61 848 [0xec6e7934d684ca4936bde9393d23ffed69691a6a19bd093f373aa09352d6a1a6a6a68d0cdcaa319f2865a92284d76bccf96529a2d43]) (by decide+kernel)
def s11d5_74:=s11s 40 [0x2623e20132e9055d3b34b0fa2010c29f9558b148f4c0c2aad08164c6742a5b52ccebeabfa82675531a36a91869791031b5988f8804cba4276085395a4c087674c3133e6b4da50a74421265125cb71476085b664b6ba804ed60f586065d5701d99afaa0c09b80107d7]
set_option maxHeartbeats 0 in
theorem s11l5_74:s11L5 s11d5_74:=s11g5 (s11h 59 820 [0x7c3632ec86c406c240aad7286c206c006be4a4a1b00bb0d780d7c686bc0f29286ba4a4a6e1ad01ac86e1ae01ad81ad01ac81ab01aa81ac039494357252560d586b06aa26b534354034d033f034c03520353034b03532c750d240d201]) (by decide+kernel)
def s11d5_75:=s11s 40 [0x16251f0874828f86c4040b1e0898c7d97a08aa5e152d39663df1df9c129e21d34ef043ad22bdd1a5ac40c69e627c36d05852f04cbaa63410d3a44349dcc61e201387482955d260439850205420b31e912f103193cc61e201387482955843a6107cf]
set_option maxHeartbeats 0 in
theorem s11l5_75:s11L5 s11d5_75:=s11g5 (s11h 82 868 [0x7cd7504909498c3e502b3140ab389a70fd4da502b14c624faabf59c4cbe537d595f94da65f28c7c56b68c5a5c29a0a35c7ca5b2b5387c5a31f0f8b08a35327213298c3e4928b784905168c3e24728fce3551]) (by decide+kernel)
def s11d5_76:=s11s 40 [0x7891f824fa2440b7988f8804a1660210f187c5c435ca38288e3c423e45629776663f08b5b8978a5dd988fc7c49f0e560498a4811ad0865c9cd3708910a5cb3010a56d21147a76102c98a6c43a6915704c98c6c402347e4c43d3b983051f17488f881895e924147db]
set_option maxHeartbeats 0 in
theorem s11l5_76:s11L5 s11d5_76:=s11g5 (s11h 64 873 [0x37095c1bf01be9be7badfe121bd0314986f206f006f8332c9d436d0377177661be0293e926a46437b036c3661ba96a43742ccacc373037a0372037903712ecfce6752c143703bfe090dbc0de0d1258286dc506baa484a7c9151]) (by decide+kernel)
def s11d5_77:=s11s 40 [0x22632e1ca8126891182053a0b6a6e102c98315710fac8dc46597fcc0e91030f93887e05bbc58fc4bd075462ece447e5da840a9d86db0584b3021ae3e287f73409d3ccd9858b2e12eda866b66112cb8e0b6a10acd82199823430f8bcc4f86da5e2010539f2f66a1f88042da7d7]
set_option maxHeartbeats 0 in
theorem s11l5_77:s11L5 s11d5_77:=s11g5 (s11h 19 100 [0x706fc07023437d2df0bf00e004f87000c37f061bf81bf01be82bb]) (by decide+kernel)
def s11d5_78:=s11s 40 [0x2629b04b9c9e41068f95a4ca24b8c4296a295a6e5b6315710f168dc36c205831310c0b0840a9712f60ea8c6cce44b72ed6102ae6202b5971df41154dc2e5571037eda942a1e2a6f31730262cbe4605ab4e1d6218b946ce632ec0d33340961d78869ece52cdd3732365d85d7510902cbbc48c77]
set_option maxHeartbeats 0 in
theorem s11l5_78:s11L5 s11d5_78:=s11g5 (s11h 27 898 [0x298b04ab3a94ea1515b235d32ab3a8c26312988e6cb4640a936ab3351]) (by decide+kernel)
def s11d5_79:=s11s 40 [0x804d8fc98bba778843331ef5300eb66c75d06553b0a96ccb336fa6fe6099b54c686606991f66e3021914ec2372102c9856d802347d4c40c8a761d68fb00468f971911fcc4f86da5e08d7106bea8fa71df1fcc47c4026193e5cb2c7f311f1060491899798102c6c5d85e347f3]
set_option maxHeartbeats 0 in
theorem s11l5_79:s11L5 s11d5_79:=s11g5 (s11h 86 103 [0x73e01d005e401cc073005e2074201cc0740073e073c073a0728072605e0072005ba05de0738072e05dc05da0736073401d027c2ec03990398039703960395039403930389039203910390038e02eb038800e60607301c6817501c796f871805d2071c071a07180640071605d00716063c2d7d6bec073018081c51730e280e241,0xe980ae80e980e940e9018746072c072401cc01cc072a07220740074406160]) (by decide+kernel)
def s11d5_80:=s11s 40 [0x18903e576d6283929f2c95ebcfa4daa636d08d765b6693f67a3f0975e9e4aecc4cbe684bd776763f1c15e902aec7c51f10c0e56049a97dcd0274f3086cc9ccb70cd34d9a65a6e112ab9ae4b98878d46e102c98cd86db024d95825a620a2a3f4622a9d8874cce636347db]
set_option maxHeartbeats 0 in
theorem s11l5_80:s11L5 s11d5_80:=s11g5 (s11h 49 931 [0x30ed01bf38e4a250ecc0ec8ffe1d89a24d550ec04f94ab5ead7f398762075407601c4a1d795ea875c57ab6f9c6a30ea00eb4d0d6667229caa1d601d581d50d0ea83994e61d4873a8750343a70e851]) (by decide+kernel)
def s11d5_81:=s11s 40 [0xeb27c12e65c4c53f9102d5822f1ef607588602059312eb004b54404647cd4a1cd2edacc3fdca04dbcc9d8244cb8589a4fd9f8fc335761125f35c976f1a1f8240cbec4ec345819ed59660266d531035615ac0d328cdba23447c6510136bb0ad47c13666f11a73]
set_option maxHeartbeats 0 in
theorem s11l5_81:s11L5 s11d5_81:=s11g5 (s11h 72 949 [0x9aec94b6f28cbb0db0b2528e4b56328bf6d25e97b49594ac6723a899aac257ddf27ea8f7fefe33f5465aae4cb756970a7f29fea73098b44667f2966a27f28a32ad109b4fd5689092014e67ea8c5ab]) (by decide+kernel)
def s11d5_82:=s11s 40 [0x2d56d1119f1f3560c2abb718116f8840eba0cacc471824c4107e682db2fb02d94ec75c36d5f6863f313608f8b08caa5ec0755776823f2ad108603e287c75d832a094f1830135c40fda1f60a8204f8b9a1a6e112c14b8ca884ced180409f00eb10a040b26326040b9a9708164c4b6c0402489d3]
set_option maxHeartbeats 0 in
theorem s11l5_82:s11L5 s11d5_82:=s11g5 (s11h 63 230 [0x1e701e685c3c703c303c7038803cc031403c603c203c607c5c3a502f8031303cb065c3cb01880617b8c0c101d0830bd80e800f280c440e7c0f140e3c0b08370f140e780f040e7406040e700b0829543c903c9039b03c8039a02f538a650f00370e640efc0f1c0f180f140bcc1]) (by decide+kernel)
def s11d5_83:=s11s 40 [0x4c78a58869de0875a457cc4f86da0b0a5e099754c6821a7489dcc61e20138748b955898b08372083e1d040a841663d225f31878804e1d22e55641a16a20f87cc47c40265d224ea3b9919810202a5d22e666262cbe4605a888c7c4f318e8804e5522e672262c20d6772087c7ed]
set_option maxHeartbeats 0 in
theorem s11l5_83:s11L5 s11d5_83:=s11g5 (s11h 75 975 [0x15f94dc75489463e2b5b796d18f8d596d546acdcc66531eb896e3516f5c2b7128b477028b66b7028bceea51b7546dd51e3373aad97355d9519aeacc5345a34df7c66531ed376addaac2d6]) (by decide+kernel)
def s11d5_84:=s11s 40 [0x80493e7c5d19d7277308b7d0b6d3e456bb3134f897aec7c572041c5a1f0e56049825c7c3c04c5cd7102828f939ae43b096e112214b966025cada421912ec2059318d8874c12e65db7c4c5841a9171f1b3314bc4040b1e7bd78898c788a95e152d39633df1f208047e7]
set_option maxHeartbeats 0 in
theorem s11l5_84:s11L5 s11d5_84:=s11g5 (s11h 98 552 [0xfbc08cc0fac0e1c0b10e845e045c07b607ac070e07a007d83ccf48588045a07dc07ba06b807c8073007da07c607d8072e07d407d207b407aa07a407c4071c078c07c2078e071a07c007d606b40718071607b207d407b007d2262ad0fa00f881a62a992b3264a1f081c31c1f381ef0d4c9583e4061f30992abf0f800e140b0c16,0x5d87d007b807ae071024c1f78c1d101f801ef89e550f780f985d0d740fb419f90]) (by decide+kernel)
def s11d5_85:=s11s 40 [0x3a52f49b6211cc66d26d108d765b69f61b43c95d989a7c4bd07550bb50815763e287f73409d3cc2199aa08152e19a91b378f2dc224430d02058b88e4ccc2059319b0db6049b2b04b4c414547e8c4553b10e999840b2631b1009b1f931774ef108487cce627c36d2f1008f2cf8bcc49f5f]
set_option maxHeartbeats 0 in
theorem s11l5_85:s11L5 s11d5_85:=s11g5 (s11h 20 1009 [0x1787aace67359cf0b54994d784a8d19584c5abb]) (by decide+kernel)
def s11d5_86:=s11s 40 [0x3c78fc2251f685997e481da917768e3f0854d89d868b033dab2cc04cdaa6206ac2b581a6cdfc28d9bbdba28d984daec2b53ee9372929ab0b947cb3013666f1207ca443623e74edb18a245acf2de452f6bb27ca245ad87527d2fb454ffc5b88ca7ff246f]
set_option maxHeartbeats 0 in
theorem s11l5_86:s11L5 s11d5_86:=s11g5 (s11h 19 1021 [0x26b5d44a62535da6a33b4d561310988cc26b]) (by decide+kernel)
def s11d5_87:=s11s 40 [0x4e57a1029305f17704c040b2632e7028567104c3e9b96508041427cbb0f87e5028553a50b09058102c98cb89ca84278b6b309f2cac409971395e9089082af4dcccd0a1d7624a833e916f69a2d2c3fdcccc099bdc99976162913f6921faa2ccb891a066a47b]
set_option maxHeartbeats 0 in
theorem s11l5_87:s11L5 s11d5_87:=s11g5 (s11h 41 1027 [0x40d17cb0818782b76440919bba518d32f0566488141291881626c12205136674b24c650aaf0567c881208125f910181020101c1]) (by decide+kernel)
def s11d5_88:=s11s 40 [0x164f97a9f4dac5f0816213b2e51670bf2cc040b1095972f55d4324b32e5ea5e840b0b1ba206fca1f2db514f9969f4a150f142051f09337942a1e29647c24f825e65a7d101968be630f1009b144e0e590127ce2bc2052623e20132e50b2d2fb4f479342c8093e422771771d57b]
set_option maxHeartbeats 0 in
theorem s11l5_88:s11L5 s11d5_88:=s11g5 (s11h 14 1037 [0x9a9ac2cde328d9631]) (by decide+kernel)
def s11d5_89:=s11s 40 [0x20593188f2af8642ab8826234dcb28402f87cbb1187e15ac0d3f8a040b2632e1b6c09369cc75834ecb8c0a84310b6b313e1b6579660255dd2a69c6053d0ad6069ba65c6650db56f6ae4209f51a79541f327c2e44143e1f6aa8593e50de852102836bb535f]
set_option maxHeartbeats 0 in
theorem s11l5_89:s11L5 s11d5_89:=s11g5 (s11h 33 1024 [0x830082e26610581054f9909623144140414147c41303ecc782a56a220902090c220896646342d]) (by decide+kernel)
def s11d5_90:=s11s 40 [0x12608a1f877851ae16e47d5040b872736117a6710a8b1f872734be618f0480a1f87b5f210606859147c34c36d878ae9970d31051527072c8092d752d6d02052623e20132e15a81a63be8b5944f342c8093e332b712f5d8c0af42052627c36d024d2f1009970ad40d31155f]
set_option maxHeartbeats 0 in
theorem s11l5_90:s11L5 s11d5_90:=s11g5 (s11h 80 1049 [0xf3396a84c50f64655cf895694484b72433ece4e5956555cf89299d910fe59151d627b3cb233598a6ed57509b266ed575616ef655acb30b0aaabce7d75792d3a723564d3e724514b2f355159261]) (by decide+kernel)
def s11d5_91:=s11s 40 [0xeceac696e10261019a8567c5c9cd12bd6343f0cd2cc4e942ed0205a3849db1b2708165c24f934e9d287da049963f0ef5c3cc423e12637f22cc5c2059d0935b47058eb44058fc387a86f10090224e0f309f0410aab882314f660bfb04023e2e932379412559c4277a38508fc4423f6c29786d840b13024d2281b658f87881a15f,0x21a12]
set_option maxHeartbeats 0 in
theorem s11l5_91:s11L5 s11d5_91:=s11g5 (s11h 49 956 [0x848858085608541e8a215098f4510a410a43d55308501eaa2140c21401f5d3995744270427044060426183f8084fbd9084a761fb846442604252c55109010906108010141]) (by decide+kernel)
def s11d5_92:=s11s 40 [0x102b2ef4157b9a3b70217572b9846e3e5ce340b6481115a041c6a0bb508149f0ab53c10bab3a1566f102eabd711127a8847ed952f0db081626049b01b65983c24c13870f310a5c435106d9f0f988f8805d0f8bcc4f86d95e09c29708164c67436d8126d696675f55eba0913551016212e7dd]
set_option maxHeartbeats 0 in
theorem s11l5_92:s11L5 s11d5_92:=s11g5 (s11h 56 1069 [0x82557e425c4906a3359d4661346ee64845453ef3a5119acb354cb1af2eaaaaafd3cf195914dfb92896a6098acc26d319bf2a1342cfbf4bf259f16]) (by decide+kernel)
def s11d5_93:=s11s 40 [0x49d07744bd02a23aabb693e4423ef04040b363ae9d881275cc4bcbee82059b151103aa7d9b4726af7d625e578b08498409f0f3931bc4097a6b0930e563cbb50816620f251f0e50db63ded897a7c754b26d3dc1f12f60ea9666d3dc421f1610932c7c3dd1c6872a85b2c22b62e12ee5424c3956388045da7d7]
set_option maxHeartbeats 0 in
theorem s11l5_93:s11L5 s11d5_93:=s11g5 (s11h 52 1063 [0x2f91443c3e452e95219a910e410e85f22d3ea21e0aca8d0c4370436043b043a0439043b043a043933055d10e0610dc1886c086a086e086c086a08662b6a219821a0e2442e04340433042e33155d1]) (by decide+kernel)
def s11d5_94:=s11s 40 [0x14d9842f400aa8e3ecede45bb8fd89d189442dedd45b98fceb484283adedc45b78fd4cc843cbadedb45b58fd28d14c4ee214bd7b6d21ad43f46563d18d97175576617cb2e8ca212f4f90e5416ca1158bf3039582db627d880973e3a7936ce87d3ec3958f22b2bc25c36dad3931bc39436d8f3c90815f]
set_option maxHeartbeats 0 in
theorem s11l5_94:s11L5 s11d5_94:=s11g5 (s11h 28 1085 [0xcc9a8765c98ea5685245a918abb94396acc2625316]) (by decide+kernel)
def s11d5_95:=s11s 40 [0x93429d5f7063f24d30afb811fd837926844f58a53b24d0038fb3b7f1f926852a5ee061d776fa3f0975eec4ec10a50f3010c3b369fa3d8008ae4133a298019218f061db977d45f30cbdb7b1ff4470810a9b0bb04ca4cd986261556ad1ac5276612f3cc046d80155087f9]
set_option maxHeartbeats 0 in
theorem s11l5_95:s11L5 s11d5_95:=s11g5 (s11h 23 1087 [0x64c335d3709884fdf15d775d09af7e26fd]) (by decide+kernel)
def s11d5_96:=s11s 40 [0x10a72a61811a11eb68677b4063a484782869ef4470810a9b11f40518f748fb628c7e240a747d13103060a65de7baf9862614c78aba5849c8f8014cbbc00118ea26001cab89a852a3e85a113db8944824d708b8728824d7497b14a3cc8c5ddc2bf]
set_option maxHeartbeats 0 in
theorem s11l5_96:s11L5 s11d5_96:=s11g5 (s11h 38 1090 [0x127efb54a135daec43ebbe8fc7d9867d1f0fabf8faf7e1f5daec4dfd2e2bb6]) (by decide+kernel)
def s11d5_97:=s11s 40 [0x19b50c74f410655e13c5ddc78b8d1f84bbbfa08c5060504e423d3d62d288bc25c52b50411ea7986f79b0fe91863cd2cbd0411ece8e897b499d30c4cf823cf96ac98047fb047af6e2c3f0411eceaee97a78231d0976d762b33c39a98052c66611b8800438fc9bfb5811e8dc00878e3e337411eba8662b7d]
set_option maxHeartbeats 0 in
theorem s11l5_97:s11L5 s11d5_97:=s11g5 (s11h 50 1090 [0xdc7889076bc44704473a02568156c5331583e3d854e658f146cd2b36ad67158445044605b5155314b888c2b8a622f18aa2228a2a87f8bd7d751a7f591569551d5bce23]) (by decide+kernel)
def s11d5_98:=s11s 40 [0x31754d3f64f41217a878332e1ae8dc12d5081861fb141d4f948a06abc4ecc5c79d2f2b3789fb971fbc1834f45650bd2f2b9278c5ebbb950fc12af2063664fe9f08d40fd78978fe851a1d7d08b432370418e1467cbdc98b910fc1326d173781028cfb9689b4bb04cb80781467d993687e6c2ab82655a420c7f5]
set_option maxHeartbeats 0 in
theorem s11l5_98:s11L5 s11d5_98:=s11g5 (s11h 75 677 [0x114cb72a94f5c9a739fef488a05f92f7652a511481144114845c4513935e9a93d7e444b0be09c3213112c112064c2280fa2889a088e7708a008982ce22782271c2248226822482261c5c2be8a2250da7c44b0449044a0449132d7f5fefd7f1120ee1]) (by decide+kernel)
def s11d5_99:=s11s 40 [0x3176334bdb1cbef039d3d63142f4bcdbd7a15a9ff88e96e136bd0b94f8e6a7a09971829b3a49f308992f04c9b41cd9969a7608732fe1e27ee643f2cc04f19d31746334631442f2f46307046e43ade21f6ad622f99718970484339531104a044bc65de0d3779c959820c62e7d7]
set_option maxHeartbeats 0 in
theorem s11l5_99:s11L5 s11d5_99:=s11g5 (s11h 67 1107 [0x98cc517e897c457145e45f275e9c14be5ab99a84c67d32f149e1ed057595e957917c9967350997ee26b6fa97ef44bc02a3e182d43f473805785704289bb66f82553fcbcb]) (by decide+kernel)
def s11d5_100:=s11s 40 [0x1fb59ab26d2ec132e02436611a81fb5917800cab88cc843e09870019a790978265da0669c567f22f0019670e9908bc132ad1801b5041957c1213b125419f78b7ba317423f147410b5d858a7fa2381ede2a2c7cbdcf8fc2251f685997e44f03b57773a3f25b5edcd97de767d]
set_option maxHeartbeats 0 in
theorem s11l5_100:s11L5 s11d5_100:=s11g5 (s11h 64 383 [0x8c62ce23202319c224812802300311281124118861178093c43117c118859c24e0c95118022d79b5114461046012e6117ce59c45e12ee6edf8b974c5e5d7c9eab65d3e54dd2fd]) (by decide+kernel)
def s11d5_101:=s11s 40 [0x1a046b4e3528f413479031d193fb0c2423582cc78c64e09a3c818e8cc243f5878279d62e11a186c9c95587a4304fecb846b03f40293826ab2063b127f6184b3a11ac0fd6b430c32e3e6a866411a8628bc12ae18ea9a741d4f86ac84ec23479d2f2b34f8489de415ca762b211a8bc14814d3e2e7061901ae9bc808dac7eb]
set_option maxHeartbeats 0 in
theorem s11l5_101:s11L5 s11d5_101:=s11g5 (s11h 75 1124 [0x16d092acc667dc2f72a93184561858495dc5189ccc6115769442708a8a79f612509aec84a31f50a2b4e693698b76b12aa4e265149f65c5745ba589157d72c46a3d09b24c2c13659c4e6d1]) (by decide+kernel)
def s11d5_102:=s11s 40 [0x1e65c2280286d4f13e09579031b308d40fd009793fa7c23503f5f25ef4287c625c12190d541357b1e0230f48660c441483e2e3d29f79f4dc2255791c9b35cd0c81fd2dc8b5b346190a5c2a5a72cc7be3bf38263c632e958e9a72b560d4866b459caf046b84686547e7]
set_option maxHeartbeats 0 in
theorem s11l5_102:s11L5 s11d5_102:=s11g5 (s11h 90 1141 [0x121012108c17a2418bb17ac60bc241918ac7d21c64a9bc23d82410240823d1ef88fa418a2400bbef88fe41ab0caa6fae2288fc08fa41cbd83d4a6936e67de5d7116105e845447c0648584564a5ce9355309294d76a6efabbea23d823d10d2f74a23c023b8ce4ab8aace2af76ad611e411e011dc616]) (by decide+kernel)
def s11d5_103:=s11s 40 [0x2b261e8bcc355704ca9461c0e16b4add3d001c218f9a885c85ddd59fbd080f4a3e09132e1629f712176f3e3f0894ff24ec120907cbdd48fc2b4bf20f645a5b8218cbf82fc808b5bdd38fd186423e091e312f04a7c818d5bcf27f08d47cb23c625e094f9031ab79e6125f0fd08d6f]
set_option maxHeartbeats 0 in
theorem s11l5_103:s11L5 s11d5_103:=s11g5 (s11h 62 1157 [0xad988152ffe5cfc26a1f519f2d33714ce7de09a4c23b3bec936739f52ea85926e5d67c55db501ec01e81180f40c6cb66fbf]) (by decide+kernel)
def s11d5_104:=s11s 40 [0xf09128d38db864dd1c431d17946b400c1863e6a2b210a97964fa057dda95ca1f1592ca7b62b9471b1caa2f1591858f97bb31f8ac853abde9c7e2b2615f7623f9c378ac802c7cbdd78fceecfa18e55161c2f0429a28f97bad0f4a3f30f430d0be083143f0e2ce857629a85870c9786b8a6a1e94326e29a5728f46178230f0c7d7,0x159863a0]
set_option maxHeartbeats 0 in
theorem s11l5_104:s11L5 s11d5_104:=s11g5 (s11h 43 620 [0x259c45204910490045f13c54c8f2a78a2479c24782470c99324dcbbc2458246814b022881378246022f096709b80a585d1]) (by decide+kernel)
def s11d5_105:=s11s 40 [0x10e0c73e5eeec7e093e00a453b049f549295e290006aa77e11e18218e8881aa97bc0c76b9f6a3f772c9c1360c73f0ef5219018e1ae8dc020eb0099700522ccc132ea9a7001aab98620f47a5981a63cec79ca944181e757ddb87e0079cb1f2e69a3f4932c8f8b38f3a5e69a19370d51e743d1863a2f28a7959800c7d7]
set_option maxHeartbeats 0 in
theorem s11l5_105:s11L5 s11d5_105:=s11g5 (s11h 63 1170 [0x294b4a4ac536dc556c2d8e2f26098078080782d7c2711aae78d7b9e354d9c7a235e09c48abe6255159fbfde1310fb260987b084d866ce4a6b3c091]) (by decide+kernel)
def s11d5_106:=s11s 40 [0xf0a62932e618980327a0c3ca74b3809aa8418d6208ea805018627313c8f9660255c00c6cc217a0835d972174585b820c14a7c5c59f425e372196f7823f1510cb7bbf0ffc06287c3e20b3a2f09f60608c6cc92d37f00197127416b5bddea5e0048431f351235785c863a3dea43f046b8638a547e7]
set_option maxHeartbeats 0 in
theorem s11l5_106:s11L5 s11d5_106:=s11g5 (s11h 41 1176 [0x4d7674518f87e1fce6a3311994cdc3f098cca62bf7eb055afa4c98262c987705e4cb6]) (by decide+kernel)
def s11d5_107:=s11s 40 [0x1f55f6a00f395f4c0836d4f04603ac030c14b803ce56c327280c7c6b41400f32f61272dde007a844609bae50050a2e6d4f2ae1ae11b57801af691fb0c9c09800a0c562e312d00121047e543151f0b165fa31c366112ab80e4b98618d77]
set_option maxHeartbeats 0 in
theorem s11l5_107:s11L5 s11d5_107:=s11g5 (s11h 42 587 [0x4842bc9c943225182540253025381731d9cfb39aec4a604a404a304a504a404a3049c126ee9349a19128809d0e8568093e7782b404a104530dc6b09341]) (by decide+kernel)
def s11d5_108:=s11s 40 [0x132e62d0429ca982894da19408532f493e61131bc7ad727a6d2853a5b8a3b042c3366c6a8f5a9b92d865d40365a373d61419765fb065d403c0a37f541813700c041d052e1ce197500d928dcf4e52e6deda856b2e13619b54a541672dc2e4032e3b25b8e6866d4aec803d5a0865371e136a00206a09d5]
set_option maxHeartbeats 0 in
theorem s11l5_108:s11L5 s11d5_108:=s11g5 (s11h 38 586 [0x962095e244a258022001b01ef895e17f0d780fc29c1165e12b82e8e2a44a257014d82548256025682568252825410828958420a25382558255013ec4a93b12901]) (by decide+kernel)
def s11d5_109:=s11s 40 [0x143074bcb236f8232552e13619b51674dc734336a576311b87de066a14ec5c625c12114d5412ad3022452970a969cb31ef8efce098f74c18d39ccb06a4335af4e578265d531a3270429c3d260439860b31e31938214e1c21d330f1572ae085395a4c087674c065c7ed]
set_option maxHeartbeats 0 in
theorem s11l5_109:s11L5 s11d5_109:=s11g5 (s11h 63 302 [0x37097a7be25e1ef897e08fc097e744b704b6384b404be04b8022d0297029704ba04b904bd04bc0277344b05ae0570305700976699689740972308ea30970096e09640e14b825b0258814b825a82590258825a02570259815c809a1eff65fdf5d12c80adc1]) (by decide+kernel)
def s11d5_110:=s11s 40 [0x56b034d9df8c7413618f9a868a067abcb2024faa440978255c32a69c2b5034c59d0189f51f167948bc2e58f0bf28c9d094c19218b1f175fd2897a0fa3e39a195d2c9f40afbc32bb47c3065a0aed17820c50fa3b616745e7185028553a50b090432af889845372cac409570c4229b9c3076f]
set_option maxHeartbeats 0 in
theorem s11l5_110:s11L5 s11d5_110:=s11g5 (s11h 33 1119 [0x26131864c833d9c95669584c51984c404c3066984c404c30662608131308130079d44c104c004b522451]) (by decide+kernel)
def s11d5_111:=s11s 40 [0x3bbe4dabbbaddeb879a3fc8b3010acd8092b8612559ca31aa5e3429f7851ae16e8f917b275459c0240e1c5754b86994547d0e63ac1a765d8dd822a1975744c1e9b9660265d534e15ac0d374c5fe31d15ab352ccebea8209b675df466541366dada8cc9370475426c314549e5]
set_option maxHeartbeats 0 in
theorem s11l5_111:s11L5 s11d5_111:=s11g5 (s11h 59 1223 [0x9496065e81965358dd57662598d54a8bcc2531a989ff7d3022ccd26867d022a629b0bf918c95bb39f24c766132d5460c5664d3182c04add260258095a2451]) (by decide+kernel)
def s11d5_112:=s11s 40 [0x5d8e3e66c4a196f79a3f3ad3b865f15ede58fd4cd14c432def247e82e197b78e2f143f7a0ab68fb874daa824556336e62ef9988d5caa73b2e8daa04d8ac6612162bb99712131162b988d55a8558663d1551f2350cae824e743fb86258048dac661216742ad2f0f344c7450270c215b2e5de7a866862c7d7]
set_option maxHeartbeats 0 in
theorem s11l5_112:s11L5 s11d5_112:=s11g5 (s11h 90 1231 [0x53322e9aa653192d532ce0b59254633098c9cb29ac92a1fae82d64c519357df0fe4d515d19c92befd19f934a7dcd2915df264b592d50fc9e7fe3252f3494abbdcc0aa134cdc0ca8bfbe5f9747bdf5c9ba515753292c691]) (by decide+kernel)
def s11d5_113:=s11s 40 [0x402bb08bd1c3211f29f46e082ed9b77b1c3614fb6614ec0fb0bb6ac47cf63070d1b8266c86d823ed9d266cc31305db577a2bb21b411f2dc60a666798099b1c350029f5cdb05d846e470d0a7c770029b3085e8256c2ec86db31c3477b11f0bb6cef3d7623e5b85d8e187f3]
set_option maxHeartbeats 0 in
theorem s11l5_113:s11L5 s11d5_113:=s11g5 (s11h 34 1241 [0x1d2e2cb369b3cf97466134c2cdefd8e6f36299b8cc7abe8dbe2b]) (by decide+kernel)
def s11d5_114:=s11s 40 [0x4cdb608236bc80bd34760873370846d39049f1838a9dacca024f8c41c7b28b2082368f41337f981f6436aac105db36df6436d9acbb3657ac4c386aad1cd8082ed9b21b2ec70d7311f08ae4105db36ef623ea0bb21b5cca7d7609165d3e57a8995e4363869ba39908f825f]
set_option maxHeartbeats 0 in
theorem s11l5_114:s11L5 s11d5_114:=s11g5 (s11h 62 1249 [0x309f47a213118b797427c8b9ba2e3145facdcba533984d30b37bf66099bb4fa36fad753265efc78b9b97]) (by decide+kernel)
def s11d5_115:=s11s 40 [0x100a6e49ed9d265cc3132ce16609972012ec60a66679848ecb900a80127b66d822ea1660997201424f1ec00c6cc20fa16648ecb900a6e38ac11f0b36cef5d3704cb8a6000b31c7c6686a604236cda1a8e2a3b59960266c208daf251686a8ec108db365166e28ec108db377aa311d8214c003c2367db]
set_option maxHeartbeats 0 in
theorem s11l5_115:s11L5 s11d5_115:=s11g5 (s11h 53 1257 [0x12913cc4c2798cdefdb9748489da309e01b89e20c4f23a27882781d3713bc1acd17e89de5be2770313b4e5d1613b018f44ec066313ac5d61]) (by decide+kernel)
def s11d5_116:=s11s 40 [0x42f41128b2e103dd3d25131943e402624755c2cde64025bb6ab2f9189871553a39b091d570b32016cc7147711f08ad491d570b37988fa10096e16649e38a7ccc12123a3e16608804f8b923a3e16609972011c54ec91c5f11f0b355c12123a3e166099711f24f47648ecb8e2b047c2cdb3bd92dc10c5091d570b3201147f3]
set_option maxHeartbeats 0 in
theorem s11l5_116:s11L5 s11d5_116:=s11g5 (s11h 51 1262 [0x117e9b89f209f274bb171f2e89ec09ea09f02613e066f7ecc27b86e2789d13dcb7c4f604f539779744f4065cdc6df13d013c8e5d1]) (by decide+kernel)
def s11d5_117:=s11s 40 [0x41c94e8f4632e618998f00299774115d00399784492875b5d9708d62659c3dcc65572a121b46eb3acb845d43dcc65972a1225137146f499730c4c1eed3dee96e0853000f32ed8207bb6b7b63b8004cbc22d4530007b98c9f1775f041eeab95098ca0122cea7c511288e77]
set_option maxHeartbeats 0 in
theorem s11l5_117:s11L5 s11d5_117:=s11g5 (s11h 79 1244 [0x30a040a02307db97bfe97e971404140014005afe13fc4c27f8cdefdb9744fd184fe3a27f027d06e27e827e0984fc19bdfb72eb09f6744fa3a27d86e27c99fb9744fa0df977977974dcbb7171]) (by decide+kernel)
def s11d5_118:=s11s 40 [0x6dd43f54f9709ec0133a370420ecedf1a7a7841c21f1d0497c29f1c55b90daecf27c52dc61ec974227a23e7907ea391f1075881c4ba9d883ac412ea1709dc7133a3b04c1c96740083b6b7be3ec2107187cd4127c86d6efec02dc7157630ee66a293b16b10744425d408397da0612538a7d]
set_option maxHeartbeats 0 in
theorem s11l5_118:s11L5 s11d5_118:=s11g5 (s11h 63 1282 [0x30ccdc26464dc9713f2ae4b8eccc49f95726e8bb176e45d17ef1759f8dca4c6df39b4c6be526213398cf8f4f1f9698b79b68dbeb098a6]) (by decide+kernel)
def s11d5_119:=s11s 40 [0x1640482f29e17cbec7edbc301052a9f12f9d5e4961f84f8c6cc92c72dc8743f08b14d990e8e4efc27c22d02456e13e5083053b16b2d05f69e9fa8c4024f9b8adc47cb853b3f54fbfb2e1148de9181073e1e093efec62def953e6e6af11f5b9b8aee927cc2262676f]
set_option maxHeartbeats 0 in
theorem s11l5_119:s11L5 s11d5_119:=s11g5 (s11h 35 1287 [0x37337afa4c3639f2e84c661f1e4caca895d5a664c1f4997bf]) (by decide+kernel)
def s11d5_120:=s11s 40 [0xe23912dc5e59e185980822d971b74dcb3012b613e24ed98eea7613e78eb98e25df2ec5e59e19b08b604884fb3304182cd8a8a77e19b08b6048860ab3f0c78488e287c9e20c5a2ff0a79c0911c7c9e20afa5e24e82d68ee2165a60070459f3388b11df800cb893a0b5a6e13e6cce001c7d8e22c77]
set_option maxHeartbeats 0 in
theorem s11l5_120:s11L5 s11d5_120:=s11g5 (s11h 32 1291 [0x189b32a2f311884c662d17984c66b1988cc57c3cfc3329ada31]) (by decide+kernel)
def s11d5_121:=s11s 40 [0x7800c78b59445fe0029e705ad2f127416b188efc0065c49d05ac5237882f2c75e1859510133a1168122813e81829e9461c88d6f64f447551053d96f800c505443cce893a0b584400ec9e8417fc0067449d05ad427a356873a8f9a8b0d3d5708b1276cc6e4771c11666e7f3]
set_option maxHeartbeats 0 in
theorem s11l5_121:s11L5 s11d5_121:=s11g5 (s11h 62 1306 [0x16d359f9598f1712e5339a4da7d6e1e89762fde97eafa2be8971e1e8970997ef4bf0f5850976edbbd9b04ca6b]) (by decide+kernel)
def s11d5_122:=s11s 40 [0xd1cd97deb800f141cd8bf103c5976e1200dbe86e34bed4f8eeadc6e577d97a2f29e12821e12740fbd04f8b58fcede823e0039d3dbeb4be94f8faaf45e53c25043c2d68127416b2c81ab0088969024e82d609000e751103151f2fd41b95d9e69001dd77]
set_option maxHeartbeats 0 in
theorem s11l5_122:s11L5 s11d5_122:=s11g5 (s11h 89 1304 [0xa5e0a5a0a440a3a078a5c0a5821484147014e84fe6c52a127b0a700a6a078a407628f89985391bb614e464c29c03a6ed8537051e383d803a0043053605370536177b614d44cc29a9da6689a614d01ccc53210a6407d4c529053305320531130c52810c53006531]) (by decide+kernel)
def s11d5_123:=s11s 40 [0x29048b2edca8f845a821c24451f17bf34bf142c8093e510e2bc62ec5e53c252221d20873754024f8c3d99b97db7830c7df78df10131e1168122813e97f863c22d81222993c4a4c790ea1ba9845fe18f08b60488a64e10f114f4c43a97f84f845a048be77]
set_option maxHeartbeats 0 in
theorem s11l5_123:s11L5 s11d5_123:=s11g5 (s11h 68 1339 [0x4f679c4c03a2662c1f66272c42535264986c9324f00e8615929843ecc21f0fb707c3e20968230ff07f83e0968858665318f6b1a6]) (by decide+kernel)
def s11d5_124:=s11s 40 [0x288715e2f244965e13e13e8183813b141e28e0a22bf8881ab439d47cd45869ecb97e845b66eee372d98bcb3c30b301045b2e3729d9cfa8244fdd971b7148091234d4dc5e59e18598082458bf863c244a327f0a79c09164fe0632e496878e9bd208b147d7]
set_option maxHeartbeats 0 in
theorem s11l5_124:s11L5 s11d5_124:=s11g5 (s11h 41 1304 [0xa9c0a8420f151c1518151414ac150014f814ac61534152014c04c2a0829997314681534798a940a980a960a940a920a880a7e0a9010aa2a38b3699cc5461262a29b31]) (by decide+kernel)
def s11d5_125:=s11s 40 [0x17f23f08b2741229b878a0d5a0b28244e7d4f384ea97b60f14fdfb8fc28422d37f1893f7ea3f08b2c41229bc41394f5e440f165c6ad0e751f2cc04cd9e684fb66ef63bad98bcb3c04fb363ba9b966020c166c54462030497fd3b1795060ab7e18f0c128cace78187c3cb20224b5f]
set_option maxHeartbeats 0 in
theorem s11l5_125:s11L5 s11d5_125:=s11g5 (s11h 38 1359 [0x132f7acd44a61fbf82693367145ec734987f04ca6b3ee852f2462c84d6be]) (by decide+kernel)
def s11d5_126:=s11s 40 [0xd5945368816ec7808b60b30130e7d87eec1795048abc04fb0083058f2754bfc060b0122a0ad0c163a5a154415d6034c244a1f0f08b409f2bc128a4f0058fbff4bca4d5e18f091f8d3dfea5fe1d31ec1a578489464e1a7114f745268bfc1463ca4c26d2f281e29fbfb1ffc08b4dfc3a5f]
set_option maxHeartbeats 0 in
theorem s11l5_126:s11L5 s11d5_126:=s11g5 (s11h 44 1365 [0xe37e3af78cd27ef698a61198ac65309a6499bf098abf137e8dfac2695f8a57eb85b3a6]) (by decide+kernel)
def s11d5_127:=s11s 40 [0x1dd3c74dc3c506ad3e5fa8372879e836e13e9d9e6845a6e2f29e13e11643ba1229bb84d81829d962b93aa24df015300d3ef5cb2024fa2440b713921515081395e878a0d5a7c6e506dc3051dc42cab93a845a6e2f29e11f88599708b21510914dde440f160d5944f]
set_option maxHeartbeats 0 in
theorem s11l5_127:s11L5 s11d5_127:=s11g5 (s11h 67 1372 [0xacc34cfde9279324d9d30c60268863a9a1590010815941d4c666463159053d520108020cb9fbd70ac430ac60ac20ac670d0f38ac40ac20d0c7935d2931580157c16f7a6]) (by decide+kernel)
def s11d5_128:=s11s 40 [0x1794f037280487ee79e8c1546eb42c8093e2928a17a73e436e7ee8f8a4af43c52e3561228f079e81794f036e8441e29fc131ff42f0e13f8223f0852f1b11f882929ef447013ebbc0f1f842a6c09f5de068fcf3449d37ec13e9ee05a604a7f01d0c2bcb10ee825f]
set_option maxHeartbeats 0 in
theorem s11l5_128:s11L5 s11d5_128:=s11g5 (s11h 63 1332 [0x2b61cba1f15a80130615ac6d27a18ad66e6bdf0ad4218ad00ad20ad20ab82e15a0657d930c56805671990ecafb26159c159c661598e010c0fb26e0fb8eac7361]) (by decide+kernel)
def s11d5_129:=s11s 40 [0x18468093e4eebb08bd6392f91992fa1121199fca0612fa6e14e8606c52f25f2007f29b8d8844f5ebd3085307d0ef483c53075306d306486af05d09ee11680445fa46a2869e9f2fd1274efb045a7a590121a8a1a78dca0d453e37266e9dbd70f141ab08b4782fd5f]
set_option maxHeartbeats 0 in
theorem s11l5_129:s11L5 s11d5_129:=s11g5 (s11h 42 1388 [0x38b9b97e97ce5c426dc1f09f4b8b6283c3f996dd3184ea48cd314c583ebd9b4916]) (by decide+kernel)
def s11d5_130:=s11s 40 [0x11135365f0a47718611104cb93b8a4ecc15e7986a6ab88893bb1d101b66117511104cb93ba1018f6006366107d1110438f8bb84d85469d824374613a022fa54a151845eb4b469fe88e10215361ec6c5bb50093e89102df0953e61122d5ec729f63b25f77]
set_option maxHeartbeats 0 in
theorem s11l5_130:s11L5 s11d5_130:=s11g5 (s11h 60 1396 [0x27c26ba33e0fac267329b46b694d3e35f442633188cd3fd2ebe5de2e32fd2e299bb826df6ddd0fb07d9843faf1]) (by decide+kernel)
def s11d5_131:=s11s 40 [0x581be9b824f805be1597cf44626e87287a3a13d7498937042943c2fecbb7796e10f5002feabb6f8253565cc0bfa5e093e107d4ab04ab8bf844f7e23a40a14c42229b824f9446cbb35347c444113b9f1735347c444132e4ee86e9d9a98be466222ab824f945d9a9a3e22209972332037b]
set_option maxHeartbeats 0 in
theorem s11l5_131:s11L5 s11d5_131:=s11g5 (s11h 45 1399 [0xd7b58584174586058505860585058339745841745841b2fc2c182c18c861f5d16005d15fc1604197371608115e415f01608160816041]) (by decide+kernel)
def s11d5_132:=s11s 40 [0x539200f6e9d842f401608e3ecf0cc1f28316b3d3089ebda944bf0c50b17d4dcbd53d2c985e9f7b3578c243b200f629b842f401bb8e3e6629282725e85386fb1ec7a2f82652301be7c3c127c62dcdd55f493e61132bc019ca37041becee1697a78206f9f1d04878be872113d2333c8fac0df7b]
set_option maxHeartbeats 0 in
theorem s11l5_132:s11L5 s11d5_132:=s11g5 (s11h 28 1403 [0x1f4b8b0e0d8bf785840580199ac2c187345fa2c3028ba2fd97]) (by decide+kernel)
def s11d5_133:=s11s 40 [0x39d3da0c3da021f1da05f641089e9e4fa81d74f6817d8fc227a793ea07d53d18b415f45e007163f26b11d9c0038fd1ac4dc294895569660261eab07259d43f621eb0a30e35a03436a5fe5e852b04a4ed85a061f1a802cab9aa844f4b261a97d4ecbbd3d53947cb046163e2ea72291d802c12c7d7]
set_option maxHeartbeats 0 in
theorem s11l5_133:s11L5 s11d5_133:=s11g5 (s11h 30 1415 [0x569ec27ba57633ad3d8f4b88cf8631ed0988f8262c9ec31]) (by decide+kernel)
def s11d5_134:=s11s 40 [0x74215b70bbc39186e3f0854d82b69da24408c8a5f29b843e9eb97ca1121eb9d0a0617ca3730c4c29ab305797cb0e857315b08dc97ca1d08ee00536610bd002b638f9985ba29186021d3683e1f493e98dcd2f0874f986434bed206293e598099d28c38c11d60a7e8087ed]
set_option maxHeartbeats 0 in
theorem s11l5_134:s11L5 s11d5_134:=s11g5 (s11h 24 1421 [0x3704fa5c4261f5efc3fd099710cf4cd59b4fa3d]) (by decide+kernel)
def s11d5_135:=s11s 40 [0x62d8c591fb24944180ba57e2b8fd91d192452df1546298c511f980844f47323adf13c7ee88856f89a3fc4442b7c4b1f982bc2110aea01bc537c492214bd46c82110af711c7e43ee96f88a3fc4b7c4343057807a90f844f5c129aef1047fb094d7787e1f802536e518c82129af70f461dbf]
set_option maxHeartbeats 0 in
theorem s11l5_135:s11L5 s11d5_135:=s11g5 (s11h 46 1424 [0x49921a8fc7d30e98bb32660fb1709887dba5fa93326e0ff07cbf4b97e97]) (by decide+kernel)
def s11d5_136:=s11s 40 [0x6367817b493e61131be13e5ee3a9fb909eed3d0a52fb26975f6c253d4f592c2952f1495eac4dc04217d3ed71cc6388c6f18da3f17b1495ee358c6918ce31946318fc62dcc22657804414df184227ab0b7842f6ba807b94dc22423d95ee2f8c5d1f980b86f]
set_option maxHeartbeats 0 in
theorem s11l5_136:s11L5 s11d5_136:=s11g5 (s11h 39 1425 [0x9f1d7a70fb469b3f0f9779fb3f2edadf1d933266f7e5fadb7d67e]) (by decide+kernel)
def s11d5_137:=s11s 40 [0x27145a72de530e36611401436a791f2ca000a11f2e4e23f84113d1c95c81314fe440b58497ad293e2d2a5c00e2c7d4e12c4760072471f1758837a7785b93b1c92f852a1fa5e8ea9f4ad5ea9fa7c2fe12df1dc7e25287a97bdeaf42856e10a5d9eab0725972376606d4b30142187d7]
set_option maxHeartbeats 0 in
theorem s11l5_137:s11L5 s11d5_137:=s11g5 (s11h 53 1425 [0x94dad19dbe9f232b1fe29fed70c27dfc662987a5c0d70062026bb6e168c27c3d9f8263168f30c76e1]) (by decide+kernel)
def s11d5_138:=s11s 40 [0xc1af4226127f20c7e3829e8240cbec5dbd716928420681c95434640c241eaa7d50d0fd2fc7f4f8dac24dd504f551f843aa9d8e4a7d5050f52f2ab5b976a760ab32e2329ffc81d2af1bb3bc20ad4fe3e8fc26d7a1729f0c984b7c7b1fc21bf5ee3c8fc7357b8937a0c3cc3d5300843927d7]
set_option maxHeartbeats 0 in
theorem s11l5_138:s11L5 s11d5_138:=s11g5 (s11h 62 832 [0x3b5c990b4470b447721684168061628d7b63d7f726167c618b3c367ce3167c18b3c330b3a6bc44705911859d3bb3b24c364c318b365a8a2cd0316701]) (by decide+kernel)
def s11d5_139:=s11s 40 [0x39ab18b418979c1cd589498578c587e098f7e30039ab15f41857945ad3001c7d98af8fd3052a2f3ccb9c0038fb369616e118a175000871f2edfdfdac5ba56a1b0912a7af7e14a97c23db5ee458c891fad2a3fb9409b7993b0489970b1849fc871fc20975ee42bf]
set_option maxHeartbeats 0 in
theorem s11l5_139:s11L5 s11d5_139:=s11g5 (s11h 47 1443 [0xd6c931adab18ad0c6990c2633188cca62b0982020c79773375bfd6ff04d9261]) (by decide+kernel)
def s11d5_140:=s11s 40 [0x46286d410a65cc2260097d24f9844cf92f0c546d694d821c88fc98e3a10ba3b0439a59818a5608738b182924c6195b40038fb36961761140143393030ac267cd5da13e78739358acc238a1b8800438fc9ac4ec228728147ce5616e0997003051f33a414a87cc021c7cf]
set_option maxHeartbeats 0 in
theorem s11l5_140:s11L5 s11d5_140:=s11g5 (s11h 67 1444 [0xb74741341387c12e23e90c128385b916bfeb3945b705b635f8b700b720b700b6e30b620b560b6c0b540f9361fc5b505b413f8b6a5be2da0debf16cc16bcd7e1fc5ae385b313f8b5a5be2d602d902d59afdbce2d882d502d902d49d16c0143]) (by decide+kernel)
def s11d5_141:=s11s 40 [0x1c4434704a5bd5147e25288697ba18b72191f8ce0b71d90fc2280286e462d057d3758acc2340143b108a1ca15a8948c2c7c010e65c4a429d5e38e1f87d801c7d990b8fc3ec29517821d80f8bda47c12265dc0a5d8c68ff92760900a3e5c5147ee810a63cfa4610f8214a7a6308bc01e147d7]
set_option maxHeartbeats 0 in
theorem s11l5_141:s11L5 s11d5_141:=s11g5 (s11h 27 1466 [0x4d6c699bade8dbceb246653e0988ed92adcaa2ccb]) (by decide+kernel)
def s11d5_142:=s11s 40 [0x7163ea6fec2956237008eaa0ae8e0a53e2ef82512f08676bd6511f85f944bcb274a2b4017fa7aa8aaf79ea7e9f7c35ebed7fa5fe14a8f825f91e3f9c378949665c3fcee003b53b129088f41224970038b1f537f6252b11b9c0442a7c7b8714155ec9e3f08442aa13d38142978429022443c8d5f]
set_option maxHeartbeats 0 in
theorem s11l5_142:s11L5 s11d5_142:=s11g5 (s11h 51 1470 [0x70acfc1318a19709f52184c690d218b636c686bb6c68690e309ad9b977be6]) (by decide+kernel)
def s11d5_143:=s11s 40 [0xb33afaafea099d54c68daca61c1cdc938a2f9a7b418798e96680021c7e5560fa10d704cea26206d4a31b372798e96680021c7d5542c4f460d2f052981728f1bf579e4ffa578445014abdc931f80f89b824f80e89d824ad437aa6488e5f]
set_option maxHeartbeats 0 in
theorem s11l5_143:s11L5 s11d5_143:=s11g5 (s11h 61 1474 [0x13f82021cd26b3782681e903345d9527f1aa7f3d2730528583000acbf5606b80310080808085a4662335819a7b2ac2797cac26330404580a271cf993be5fa0a500c00bb6052806001e6]) (by decide+kernel)
def s11d5_144:=s11s 40 [0x4e62fb9a019811f899e44c058b2ee1b308965f93363332cd4ca2a746e9998294e0b34701393e0ccd534710363018871f330a95bbd72c9f7aefdc127d122a4688816e512521c46cb1767463fa08791f2ca00604b12b8e081527f5]
set_option maxHeartbeats 0 in
theorem s11l5_144:s11L5 s11d5_144:=s11g5 (s11h 73 257 [0x385dd05d205e0062ee02e882ed82ed02e81c2ec82e31c2ef831760173c1778e175c173818b9a345d6062ea82e282d20d0fe1ff85a405d805d705dd05dc07d165c17500fe3176c18c5da05d605d9167e17606f38bae0bac0baa0ba80b480c62d202e402e21c2e983171c170c1]) (by decide+kernel)
def s11d5_145:=s11s 40 [0xa0e3eabed401e72be98106cd65387000e3f62f002962b57839b88027166a7872ae109611ca3731b1ccba3596e1d6018607871f170051e860b10de83400f395b0c9ccd65387000e3f62f003072c6002d3b6ab0b71ca021f6a3f23f1dd97a52a3f0e74f405a5010eb07d7]
set_option maxHeartbeats 0 in
theorem s11l5_145:s11L5 s11d5_145:=s11g5 (s11h 79 1505 [0x113a127349a7f17930e40d02677307d84ff1349afa62534feb19ac0cf0e6b912b4f8d29a323fc0d03f45a13d3e40cf3ff5098e2c8b466138522d18c1939a4e04acfcdbe27a664fe4ab7932a53f26654b64ca7e5484c67df3332b]) (by decide+kernel)
def s11d5_146:=s11s 40 [0xecab30d17033dd1d070f393f4e4e1cb8ce3073cc00afa0345033d0a21c4c974c9547cd47cb457147c947c7427143a347c541e15bbc01418f5dedc01e65ec27a408349c5bca61c58b9803a346e71b33cb12b8e083c27f5]
set_option maxHeartbeats 0 in
theorem s11l5_146:s11L5 s11d5_146:=s11g5 (s11h 62 1528 [0x3572d6f1593b27a4b48c46d587f1ad636122311ada0f597656524fcdb979c4c3f8e799987f19493f22358c56534723530fe28646662d6d191]) (by decide+kernel)
def s11d5_147:=s11s 40 [0x4258472846b476c07163ea600a3d0c1621dd06801e733619399cbf44b3809ccaa71a001c7ec5e0060e7cac1ed40457250ec10b1cd9be7a37b96e7f6c25b4ea0333533d6141971ccb8fca6e3fececda89b8e65ca54b70e75001ad66a7a72815a399718b0ee00f0e949d3]
set_option maxHeartbeats 0 in
theorem s11l5_147:s11L5 s11d5_147:=s11g5 (s11h 76 1524 [0xd497e556f3c49b7f862213f8c480c460c44767e87230b16fdbe30a830f830d03108310030f0ce461f061e0614061313f8c3a5be30c030e030d96f8c2e0c340c325bece4618061706160615061421c8c265bed11814181018c0608c240c220c040c2437e63008308830002ff8b68bfc0bfa70c200bf80ebf]) (by decide+kernel)
def s11d5_148:=s11s 40 [0x448d11f351f2d15c51f251f1d09c50e8d1f1576f005063c00799bb09e9020d27276fa6598099b54c6801599664da273585964e83400f399f4c083672fd12ce02732a9c680071fb178014b19cc63e2007042c9d3]
set_option maxHeartbeats 0 in
theorem s11l5_148:s11L5 s11d5_148:=s11g5 (s11h 103 1573 [0x379f3f0e7e5acfdba5bceb3af821338bcab96c3fbcf83f989592de75e7e5a4f4495953221ffa6927961ff668e7ba61fc7248ecc3ff0c8ca591d9a7f21153ff4c671329bcc4b4af27b3b7d69fd263fe453f9cc4e69fc4e6b5f08a9315f3914fe37f2a7edf1]) (by decide+kernel)
def s11d5_149:=s11s 40 [0x64e8afa7f26c7e1965d920b2e7073668023be20438f9740119323f1f94ec7fd43bb37252a9d873b06b59cd873d38106e4e2ce3e9da6062a5b1c88b1f931c747761c08354e8c51559911b8112e5070f393f4e4e1cd8da2885d999669a021c7d4c010ba7659012c5b]
set_option maxHeartbeats 0 in
theorem s11l5_149:s11L5 s11d5_149:=s11g5 (s11h 76 1606 [0x50d82733e6736f9391994939d4cecf24cacdbe5a5ac8dbe2931372bb7cd48b0919afbe6524c49994f2a657cf109352c248c9b9633c1324d5662c644a62665adb5848c63d33323d310987fe1e]) (by decide+kernel)
def s11d5_150:=s11s 40 [0xca71f911a04490ba3e1ea5b8264da0e6ccb8c7bd80871f2e5c61f870821c7cbe528ca31f8d0a05b91f0481c38ae8e287c5c345033d5e590127d510c5a057e508fc2b5034c62d1f1995b95393e95e39973ab1dc32410e3e5ceac3fe0a5ce024039383868a067abcb2024faa440afc9f15f5f]
set_option maxHeartbeats 0 in
theorem s11l5_150:s11L5 s11d5_150:=s11g5 (s11h 41 1622 [0x27c5c2f0b04c5326f33c9826331d826c2cc369af8918c26cd4c134ef8a6]) (by decide+kernel)
def s11d5_151:=s11s 40 [0x2a3844f671bd2c57a78227dfd7d31f827d143e2a6a6c2adc1a3dce2c2ad834609878cd9b31876e1893e360b2ad0fe61211c7cdbe883fdce6644d4c1283cd97cc8999827038f8b9640438e9fca90fc72812265c2c5043471d0f8209755c70e7a0335ed0147e1e6874a4f8448e447c5cb2022175f]
set_option maxHeartbeats 0 in
theorem s11l5_151:s11L5 s11d5_151:=s11g5 (s11h 45 1607 [0x74b8cbe7fabb0a8e87c3ee4dc32f19e465e13679e1978eeec7e619741974619701914a326047a91ea32e032d85228cb66761]) (by decide+kernel)
def s11d5_152:=s11s 40 [0x9ca8ecb72b4033b613d4b19ca0f96bc00799db09e9020d2717a08222e803ce56c3272b51636ab78d3b116363a09aade18dc40301b3bd942f44ac7e6f29e807ccd41046744753d5cda9e67452ea106339601d6ce8caa7a099d647ab05090fb97181d3a3d0eb00c303ca0f8e803a77d]
set_option maxHeartbeats 0 in
theorem s11l5_152:s11L5 s11d5_152:=s11g5 (s11h 77 1632 [0xa4aa5294baede66f2b14bf508c40928e958a5fa0a380bf9d2ef304d01ef4950198d295763a529b84c0682df580ce1b9737e1940631bfa7fdcb80da378ba2ab761f80c62ece69f09240928019809246ffd8ccdc27d1e8f517ec263d]) (by decide+kernel)
def s11d5_153:=s11s 40 [0x138a32d0ad677e31d36a172019d1d94d89e9c9ccb7828007fb6a4329e82674a31b0c6e429d05b51ed06801e733619399c966800273278630ed06801e72b619398319ad27021dca987130074a798e966800272aef91829d8d2674c31300507ed]
set_option maxHeartbeats 0 in
theorem s11l5_153:s11L5 s11d5_153:=s11g5 (s11h 52 296 [0x33908b8ce20294028e4bf433805fb1794171819bc3b9466f0dc55df633716f8cda0cd8762dd033582d2833516fc7c66a05ac06691746672df04d019a016d03745d5f8cd20cd0025c7bf199c16b01]) (by decide+kernel)
def s11d5_154:=s11s 40 [0x586041ce65a4caa0035ece6c3271663ab4a00cb0c9c098f00301062b1d9c8996858b3bd1401c339b0ab402a2c7e545153d08900cee24f6726d6859caf25000ed67282c35a31a9e82675131036b48533afb5df4c3130a6b455d3d28d5002cd507f5]
set_option maxHeartbeats 0 in
theorem s11l5_154:s11L5 s11d5_154:=s11g5 (s11h 80 1456 [0xd0a0d080cde0cee0d060cf60c3e0d040d0200840c3c0cda0c38750cda0c3a1bcdcb8d000cfe0cd80c361b8cd80ccc0cfc22e33e80c000bf833d830d033e033c033d8020833d033d030c833c88ba402102e2833c033b8021033b00200021833b8026833b11f19d48f8ce82e8ce62ed5f8ce80cd004e3e3398afc5bdfc7d2bf]) (by decide+kernel)
def s11d5_155:=s11s 40 [0xeb00c505303c10f8ef44f50226b42153d4051adf89eb628d6850a32aa329a1b4a14ea7a24ac19f6d451d8216bc803cc0cbb0a5ec33aefaeac36adfae14583ee5c5042565ed061eb0a0cba85740095a3da0ced8f4d6ce4f44dc028106a281f1d008068f6830f4e507dd]
set_option maxHeartbeats 0 in
theorem s11l5_155:s11L5 s11d5_155:=s11g5 (s11h 79 1667 [0xdec3481d04184afe3fd809277da2fdf68ba2e8ba2e8bf65fb1a381a34ed47c68c068b0e6d3999092f26a72c93eaefa8d1e3bea82468e068d02634603458345034383449d45c68a0689068804cc969e8d100f51700e8010c1a181a1c1a1843d]) (by decide+kernel)
def s11d5_156:=s11s 40 [0x1f043e6bd88e53d00dfa87c111cb3a74e5e9e084727c76c24e47c00a55dd18d80675f54227b60decae113d345a08604b6601032a7901d65fb068a97b01974fe578fc4dd823e10632a97875ce415680430b48003f686018a87c7bd81d6018a0a607991f0b8f7b03ac031414c0f25b48c959875806181e147d7]
set_option maxHeartbeats 0 in
theorem s11l5_156:s11L5 s11d5_156:=s11g5 (s11h 48 1466 [0x34a1b8a8d2432f90f1a4cf594693066206903d5519805d8d241bcdec3480c348034880c680c61c5fb2e0c3831200bb1d55528c461bc1750deab51998605b460418661]) (by decide+kernel)
def s11d5_157:=s11s 40 [0x39a117afb63f0f908bd7d91f9aca7c52d6e1aa113b11d1f74bcb44223e29e3ea8bc12e65c4c53f9102d55e2329ffc81d297beba8f3755257a32e9f74b770bb6595e89ba7cde57b6903151f042997a49f308995ef9300fa1052ae78be23be92fa05f14f9c8bcf045c7d7]
set_option maxHeartbeats 0 in
theorem s11l5_157:s11L5 s11d5_157:=s11g5 (s11h 36 1684 [0xe9ba5d3216aba284c66bee54666f12ef6aec2bd2fc25f65ec97a0bd013108c409a77d76557977351]) (by decide+kernel)
def s11d5_158:=s11s 40 [0x3d598119677f303a4032da0c3cf19d3db5e892a0cfadc51d042d767ba117afc61f847e5925e8c4b0484233a9ca89c6091f1215e858a7fa2ec25d3d54599718308bd59f1f844a3ed0b32e382117a8ae3f0e108bd7df1f9b7a19eaf42b53ff16e136bd0b94f8df845ebeebf]
set_option maxHeartbeats 0 in
theorem s11l5_158:s11L5 s11d5_158:=s11g5 (s11h 47 756 [0x1a6c1a642e6f7c55ee52e34e034d95ca8d340d320b74216a2f695a2976ab94bb174c5d1be045ec08a542b1bca952ecc552adba5d31766]) (by decide+kernel)
def s11d5_159:=s11s 40 [0x138475969acb3a296ba800d5673418787dd82d100c5061e677d2853e732d004f6cd6830f0fab1d1e166a02838faafb50079cafa6041b0633513170835cae4702d403a5bccd401a763418794e9670139518b9d8898b3b91816a0196d061e8cc0010148256a07dd]
set_option maxHeartbeats 0 in
theorem s11l5_159:s11L5 s11d5_159:=s11g5 (s11h 119 263 [0xa80ca41ac81ac41ac00ca00b9c082c1aac1aa81a981abc1ab0e8d4a0d5c0d520d480d5a0d580d500d460d560d54746a906a80a051a9c1a981a941a901a8c28146a1069f02e2017a3a17200bd01160350034f05cde170834e9d0b801a8829142df1bf864e05c8171a841a808f8d3e0d3c0d3a17ef4b84627420d069c069a0a7d1,0xe8d6874b8d740d720d70746b706b606b506b43bd14882e6f14882e290835982c31d1acc5d15e80cb808c4ef432d023106ae06ad06ab06af032c032206a7024a022c032b0a150c]) (by decide+kernel)
def s11d5_160:=s11s 40 [0x129870637214e84d281f682da8f683400f399f4c08367259a0009ccd061e18c747859a80a0e3eabed401e72be98106c18cd693810ee54c389803a5a0c3cc74b3400139577c8c14ec6933a61899ad7e75d403f2b39a0c3c6e88e84f47ed]
set_option maxHeartbeats 0 in
theorem s11l5_160:s11L5 s11d5_160:=s11g5 (s11h 84 1717 [0xd2e5fa0a51d2f26417f13f8d920d90174414fd5ef4fd51b181b1404d01b0c4415045092808c42e3639324147111504d02e361836209fc6c6012e06c506c4012810a51b081b0004d0ed1904d041146c106bf0de35f09fc6c30b8d7a204b464b8d840d8247c6c006bf06be06bd10a52fd1ae81e8d78171aec6ed46b91cd511ae01,0xbf80bf9]) (by decide+kernel)
def s11d5_161:=s11s 40 [0x1531a0a6d5d5260438a675f6bbe9814d691daf5f6bbea614d68aba7a51aa0059adabf4a7b418799df4c9c5196800ad6743353df8a00e99ad061e94c05c806747653da0a38799dd89efa51c9ccb7828007fb35a0c3cd99d2192f4b30104187dd]
set_option maxHeartbeats 0 in
theorem s11l5_161:s11L5 s11d5_161:=s11g5 (s11h 86 257 [0xde09a036f036c9d04d02e36e836c0371837103700370837000a3836f836f036e809405fa094036e036d835e82d4836d036c836c009702d485fa09700c005c6d70bf46d306d13a36b05c6d506d206d006cf3a36a05fa5c14a06d306d206d106d006cf3bd1b3817d02e6f1b382e3669d2e366036582f982f91d1b305d1b2c1b281,0xc051b801b9030541470]) (by decide+kernel)
def s11d5_162:=s11s 40 [0x1e98106c9c098f003013743153da0c3ccefa64e44cb40058b3a1929ef450070ce6830f33b618106ab402a2c7e545153d08900c505343ccee24f7d32726d6859caf25000ed673418799db0c08340d68c697a152da96675f55fd4104147dd]
set_option maxHeartbeats 0 in
theorem s11l5_162:s11L5 s11d5_162:=s11g5 (s11h 98 1755 [0xdee0dec0dca746f506fb0bf4b83000df40df20df00dee0dec0dea74041004106f406f306ed06f20ac5c12094037903788094037805c6e406ef004006ee0b808074b8dd80dd615abd1bb41ba81bb01bac1ba81ba01ba45d1ba01b9c04b81b981b94cf2097009a1d1b8c104d0eb236f8333798904044a543f05e8ea52a371026f,0xdfe0dfc5d929255a9bca49b9704d0e97e8df40df0746fd0b8df80df2]) (by decide+kernel)
def s11d5_163:=s11s 40 [0x3f577d7561b57f2efae2c2f210900cbda0c3d61819700c5061e676c7a65a1066aec7426eae841bd7817a106f909c9010642569e89b8062830f2ba107e996d061e676c3020e732d2655001af673619e98106c9c598f005a50104b07dd]
set_option maxHeartbeats 0 in
theorem s11l5_163:s11L5 s11d5_163:=s11g5 (s11h 107 1792 [0x5a09673d2e0971d32528257d29ecc949f9592b3723d4245af5ec9692215a6b37d25e4defe4c4bcc665cdf1e5185b93332f42653129f7a65fa09400bf873e828e2c8355f6ccd8998d4df0a7fcaddcfe9ff3de929211448152fd15989335404108c99ca40a898901042d2464ccbf937b997f26729a0a9cae0998d5fcb9933d7a2b]) (by decide+kernel)
def s11d5_164:=s11s 40 [0x49d4f4d2e672598099d94c3959b974232c245accebed77dfd59adcb35ebed77d0e9acd6af1a7b02b36acaa8ca686d2853a9e892b067db51476085806e5fad196d0b3506bd3d4b36222b06ed9999962799d4b344455eb6197614b84b07dd]
set_option maxHeartbeats 0 in
theorem s11l5_164:s11L5 s11d5_164:=s11g5 (s11h 103 1807 [0x1a1737808e0e460214009002f60212022c171c881c781c70e971c841c741c6c1c981c941c8c1c901c8c05ec1c881c841c68037c2fd037c044c1c801c7c1c781c7403801c642fd038004541c701c6c1c681c64e81f277a5c7183a5fa5c0410b808017011c2e02405fa5fa5faaaa9bd1851c5c37972e6fe8e280e24171c4c1c441,0x5fa0bc817c0395839503948394039380fd1d1c981c800438e822c0e4a0e3e02]) (by decide+kernel)
def s11d5_165:=s11s 40 [0x124d3d0d16067b5a59429e099d27b4f552853d035a5725eca63608d688e8fa29e3eeab4b30133a51870235adfa29ec11d1f56b4c7d0c342207d47dd1e854b6a599d7d57f504ceaa6345cdaba1316106ae675f6bbee45cd6e5aaf5f6b7e85a845c7ed]
set_option maxHeartbeats 0 in
theorem s11l5_165:s11L5 s11d5_165:=s11g5 (s11h 102 1831 [0x351cf0e8e800e7e0e7c0e7a77a5c73c3a0bd01791d1cdc1cc00bc405e808381ccc1cb81cec1ce80bc00ba010ffdfe85de7be39b0397810781770020839a0176839c839c002000be017606f05e81cc81cb4e882f4171cc41cb011cdc1cd81cd01cd41cd005f01ccc1cc81cc405e012fd05e00bdc1cc01cbc1cb81cb41cb005e41,0x747470746074407451a851d142fd05e06d1417f074401780bf40df1b85051c1d0c037c1d08e8e8275a]) (by decide+kernel)
def s11d5_166:=s11s 40 [0x1b4a6e5f65330532fd32f51f9d1f9532ed32e5180518153d0d16067b5a598099d54c40c94c6c23ad6ba35962deaba23a1eec7eaefa296ba88e88db1fcbbe86a88eab92cc04ce9461c08d6b7e88e8fbb5ae8b45996e3eecea0d847d]
set_option maxHeartbeats 0 in
theorem s11l5_166:s11L5 s11d5_166:=s11g5 (s11h 116 1857 [0x3a983b20531d480380e971d8c1d741d6c1d44e971d70e8ea00ec67474f017c07620761075e367d2e0bc83b003af83af03ae83ae1d1d681d381d6ce8eb402f60eb20eb00eae0eac0eaa0ea80ea61e91d2c5981c00ea60ea40ea20ea02cc74f074e3bd1d342e3a603a5023a49d298e960e901ce1752e3a503a483a4013e897e97,0xe97e81c017e972fd6d14bf4bf4759076907683a3ac03b283b003ab9d1d9c925475f0b8ecc4b0a3ab03b283af03aa80bc83aa]) (by decide+kernel)
def s11d5_167:=s11s 40 [0x2cc04ceaa62028d6ba0ad606994675fabbefc63a28da977a662a7a598099d7f92929ad74172c2cf94ce85fa3eea661a7a1a2c0cf6b4b28e026743fd3d54c40d6945e4e4a6b5f6d05253d2cc04cebfc9c53628b6840a17d]
set_option maxHeartbeats 0 in
theorem s11l5_167:s11L5 s11d5_167:=s11g5 (s11h 78 1898 [0xa6d3fb3d169900a5d6462825c09749b4fa5d66f30120a99195afa5d773051c5829477a2d3a971011c1898ce6625c567d35f3d5997e97037ce80900809008cf8c84da255b42a09400240be97e978a0bd85320157d1]) (by decide+kernel)
def s11d5_168:=s11s 40 [0x33453d7d52cc04cebfaa254d6891a2cfa667a7ad088d8e82259d7d52cc04cea25d5a2a6b43b5115d04e53d2cc04cebfab46225b502a6d42151f7d3335152d0df50a35332d111d0ded06f53325331cbd0d1606784287ed]
set_option maxHeartbeats 0 in
theorem s11l5_168:s11L5 s11d5_168:=s11g5 (s11h 62 1924 [0x1b33f2a665480802cc041166020802082b32695a609400bc08bf4b80800080172a55bd5a92125802009301041010039ac040004017d05f0a120208be940bd2fd04b82fd05e42e5fa5cbf4bafa3d]) (by decide+kernel)
def s11d5_169:=s11s 40 [0x6c68666850e99ae99aabd7ea24abd7ea33ebd7f228ebd7f22168fc68fc28a9a86fe84ca99a69e8cdb054d9b999989cac4e304ce8cda0a9a6e44e544e34f4b3012263a0b16086a2675fcbbef463844bc842f57d]
set_option maxHeartbeats 0 in
theorem s11l5_169:s11L5 s11d5_169:=s11g5 (s11h 99 384 [0x4077210ed20e8e27ea5d3f52fd5014ba2ea0297a1da01d182e9ca8ee224e547710bf53852e5fa5d40517481e701e6c993d9926f174409341e681e6469f5a66f09302e5d4052e3cc03cb85c79607950bf54051e501c141e2c1e301e4c1c0037f479207900ba80a3c883c783ca03c983c703c503c903c883c50331e401e3c1b981,0x3a5fa5c718079e3a5c79d3a5e878]) (by decide+kernel)
def s11d5_170:=s11s 40 [0xf31e31a979660263dd2ce006356793fe9020c6f30a96700e91b9e31e09c38c14e8e93021cc2941400f31e28a97be39660263f82ce00635761270de98b32fc0770081939e31e09c38c14e8e93021d3003e1e2ae4791f2cc046b807c30f99994847d]
set_option maxHeartbeats 0 in
theorem s11l5_170:s11L5 s11d5_170:=s11g5 (s11h 85 1685 [0x30d822c918dc62bf36546371086586e116cb270f8f4647c6e0014718d951b7c61b0dbc22946cab46dd15fb0d807bf4319cca35f83d1035f0ba47a0063d1031b70369467528db6218f440d7a357bf1e840f9b4a36d03d007528f3e1cea90c6d90da518f3e346d83df87d779c512fd]) (by decide+kernel)
def s11d5_171:=s11s 40 [0x4dd970e75001ad66a7a72815ac5cc2c78538f8e10eaba630a9e830f3293021d9730c4c01f1f27ec81ce9e801af6676193813002d3079130162cbb86cc2255701c9999e40c2f41c3ce16680027267860a3e2f6127524062a1fa4e0438c147ca602830f184f]
set_option maxHeartbeats 0 in
theorem s11l5_171:s11L5 s11d5_171:=s11g5 (s11h 45 762 [0x6c706c603e36283d002d7831e801e7c68d880cd40d280f4c0f4830f422ad147a305bd07a606c307a035f8f4a0f4a0dc80f4407f16a046e3d20d8ccc1b8f3e07f1b0857e1f612801]) (by decide+kernel)
def s11d5_172:=s11s 40 [0xf36287c3cb2024f9c21957e6c8fe821e4f9421945e00284b1f173c2fe22ca5c7fd9d981cea0035adcbc01698e83154db40058fc9f640e75eda40c547dd1800ce07cccf17c29fd25e01c2761f7392f01c93b3d810f8858a6ccf7cb73fb50025b66a7ac3032ecb8ffa8076147f5]
set_option maxHeartbeats 0 in
theorem s11l5_172:s11L5 s11d5_172:=s11g5 (s11h 31 1959 [0x5a0480920b0cbd501081609f1bea9daebfe38153c51ab8a3dc0bf8b8a61316]) (by decide+kernel)
def s11d5_173:=s11s 40 [0x7b621f39418fb1e919b686f2979e9ca79cb48d84fce04a79c0c543f4187997f4c9cd39adb0b9d9771c1730065a9bce4bcb28002e07c5c20e722fa0c3c1feab8040ff4054224a6e598083fd45ce1668e0382a3e4e70515178041c0f938c6a5ff1b30b900a79c1d94bed3647dfd800cb6f]
set_option maxHeartbeats 0 in
theorem s11l5_173:s11L5 s11d5_173:=s11g5 (s11h 47 1899 [0x1cc3d683d803d783d61c3d7001d0c3d805228f60202a3d78863d70c3e1ebc1eb8e323d68026052a94ca9bc3d60b1b30a4311ea81ea46161]) (by decide+kernel)
def s11d5_174:=s11s 40 [0x69fc62830f32fe9939a731d60d3aaeeb92e600605373c9ff4979660265d531034e15ac0d300e8f976cd1fda94827d42a747fe4a6cdc053ef5c7cc9f0b90050f87e70a66fa164045f1d928afcdd1fd043c8172859e3b28f9b495e24a739c0028e7cacf585f]
set_option maxHeartbeats 0 in
theorem s11l5_174:s11L5 s11d5_174:=s11g5 (s11h 70 1310 [0x3877a186d106d006cf0638b038a81f66e1c181c081bd061de41ecc1de0e723d89d1ddc43d883617781dd81dd41b3897e1e90d9a0ce00f640f9b1dd049e90c77306c3d88cc99921b300a60ee4350ee235df1]) (by decide+kernel)
def s11d5_175:=s11s 40 [0x20d110c6a5e782153f9c63f5b7454f200fda9b9b495e24ab3941475ac0381a38508ea4023ee1e97faa0c1e9cc7a2cc7da2880034282818a80b70be015163f0e28a979e40a79418d4bd6bc80181a1c349f0d329e8f83e830f311e55f0c8557009f0b8d04265b966025000adf87d7]
set_option maxHeartbeats 0 in
theorem s11l5_175:s11L5 s11d5_175:=s11g5 (s11h 75 1915 [0xf7c30f7a07d74656aa68a456aa6677d87b907ab07ab170f7815ca3dc03de03dd89eef8f76271ee8691479f4f1d32c7ba07b903e562a1cad8a4f5c3d983dc05628f6a15abc23db83da03db023da88628f6833785235161]) (by decide+kernel)
def s11d5_176:=s11s 40 [0x27356598098446c08966d52ab6800b1f939dc917d061e66df4cb301076ab6008eacbb223604499b681dad4c00e0963e173d614f41c11a2e54e457841a0a07c3c0172a2f0832cc7da24018a8fbf70f52bf918020707cacb2024fb418d57e728fe821e2f8c6d86f]
set_option maxHeartbeats 0 in
theorem s11l5_176:s11L5 s11d5_176:=s11g5 (s11h 51 1981 [0xa9aa4d72d0c466b1809a0c65337554f511f08c4db51a43184c3e5319acdb55f336966f213199b0acc2cc1f1]) (by decide+kernel)
def s11d5_177:=s11s 40 [0x164045f14544afce71fd043c9fb08106578050a2aa6000c1963e5dc008d0ffd0b724016b504828113890ffaa09340899c7c7b44f237b43d38f8793ca2ff4e4e2ce1c3cd4d2d32e1e6010d2d23123ed27023e1e00e95018a8ff44e6015163e8ed051517d061e36c072f47eb]
set_option maxHeartbeats 0 in
theorem s11l5_177:s11L5 s11d5_177:=s11g5 (s11h 81 1991 [0xb87d1186b87d11866353947d00d8553d446c1e3e79c6c2ebe92fca6caa2f61f3c1f3861f2c61f3861f3461f341f305fd4da553d4dc51f3037559d49e9299f9379474cee587ca0e67e587cb1926015e4a61f241b33d919be961010c6]) (by decide+kernel)
def s11d5_178:=s11s 40 [0x1e8b31f6891062a002d8a16fc9f10d45e8f83e830f30b3017456c01200aecf13e162c10de8a5061e66fd327356594001336793fe92f0b1608680707cde748fdd23842794bcf586020e8307d87020cb34700d7b48f82b0c7862a3fd199a22cd1c038547eb]
set_option maxHeartbeats 0 in
theorem s11l5_178:s11L5 s11d5_178:=s11g5 (s11h 66 2001 [0xe4c46a33398d2670aabca535989c2a712f47911c7957559a448c8963855a49c4a71a9c8af3e351461b5135d594b47918f2c13998c55a539ccc7a67128c78e2539f0bce2484c4de51]) (by decide+kernel)
def s11d5_179:=s11s 40 [0xe812345628e0bef74176415893e3fea01d92e82b1e8f87add93e1cea0035ace9bca3e107398fcef47c54e7023e1f9da99d68fde9613d2041a4e419b41530c543f7a3e156c1a30008f87e641210c547c2ad068cde01c151c4448ee011f2e54bfd5060f4e447cf]
set_option maxHeartbeats 0 in
theorem s11l5_179:s11L5 s11d5_179:=s11g5 (s11h 75 2013 [0x31196d0d4312227567d301af22a3c82862204f83ce2558d4dcbbd9499711994ce4541e9345cdcbad948b201101bccdc4ac89bb31b8e0c8dfd5852368b290e34a4702a6eee84ce15199c91]) (by decide+kernel)
def s11d5_180:=s11s 40 [0x12cd4799e88a979aba820c4de71f1ee04190eda5fc1a7e4d5873a820c6b5ad1379c9f1db1f873a0d6a7b4141067a71f0f003b68be75863cde4f27f3d43fec595d007fa87ec7a63c39cb274aa41f0e72cce9548043e10738b1f0fcf34cf147134711446f47f14b09e9020cad4e5f]
set_option maxHeartbeats 0 in
theorem s11l5_180:s11L5 s11d5_180:=s11g5 (s11h 72 1613 [0x3fa83fa03f983f503f083fa83fa03f903f883f983f803f783f903f883f803f783f703f60c3f683d803f703f68383834203f61d8ca6747e607eb387d50652070406813a3f503f583df83d1f94e8fd20fa808e060fd40fd20fce0f5e0fd0747e710f52008a27b58a287d93a3f31c3d783e503f29d1ea41]) (by decide+kernel)
def s11d5_181:=s11s 40 [0x3b27b4187ac7a3e1ecb3411c083220b200e0e8137b08ff61f420fd503e0f357609b805020f8503e17357609b806020e829b01cb81f337541400f33a3ae9e942b6a6aec13700c041d0676c27bc17501c9790e7a087cf304dc030107419db09ef03d400d6f23e726f39ee8f9fda12daf4f4e5f]
set_option maxHeartbeats 0 in
theorem s11l5_181:s11L5 s11d5_181:=s11g5 (s11h 74 2031 [0x531fe4399a95d3a2286a430ff20ff00fee0fec30ff224ce755a5523a1533be3fd1c3fd1d645587f907f30e2500e861fe0010c6e808c22ec02300c39d0d18ea0118011845fb1fdc60118ef65fa8b80740086008c0fec2ed91500e81010c16]) (by decide+kernel)
def s11d5_182:=s11s 40 [0xe7a0b7f64f596d5e7f684b7613d3c44164f9eb0c0cbb0a5c03a3e173d614197614bb36e9c27300a3d618197675d2ea01c0ff9f391e14f405063dd7bd00799d3b74f4008ab6aebe7ac3032ec297675d2ea01c763e39197614bb1ee9a770d58ffb3b7a5b6c10edfa6f]
set_option maxHeartbeats 0 in
theorem s11l5_182:s11L5 s11d5_182:=s11g5 (s11h 85 2043 [0x824830386023e2ec475d372334984d6679ab1e8a13699eaac7b28b1ecbc5c6e75e45c147017f2e75ef6e756bd2fa2eb0a33ebd25f8418c01c33c85e880da06926aca1a9821319f5c8a5fae45e88cd81470466c0bf8533984c669359cd6b]) (by decide+kernel)
def s11d5_183:=s11s 40 [0x27f8a47d6144a13f4523b04a798185127d5b861bce5c3f04f8a24f9d71f2e1a7af3d97cc21f04a7a3d8c556098f18296b4073097e7faf4eb480283adf3f47e53a67eb770a75f512c7e53b9f6844b5ee7ca1dea305a6e67ea10b4b56cccfd12d53765d25b4ea00f37f9f177434e8f8cca08af67d]
set_option maxHeartbeats 0 in
theorem s11l5_183:s11L5 s11d5_183:=s11g5 (s11h 69 779 [0x12c0204c5d203c6f3901a1018102471022536a409840814e290240c81108101a25791f4d4ea901e101c0c80e1b97480d397480c1397e8e300f3c358aa5ec552fda2f62a97ea6869a6bf1a586202c620280c4c61f9010f01]) (by decide+kernel)
def s11d5_184:=s11s 40 [0x452b72915d875a3ec0132e18a9693efed60eef862af492dd0fbe18ab843a5da3ecc28aa2af1bb2dcb30131e31a739960d4be5b4c25da5e3529ed260439863d2e53e192f96fa021f9660263dfac634e7c2a7cfeab6a64b74bcf853da4c0874cc7bf9a7f12dfa3e7b]
set_option maxHeartbeats 0 in
theorem s11l5_184:s11L5 s11d5_184:=s11g5 (s11h 13 2068 [0x17f5e86b021852e06ac306aa0b57bf]) (by decide+kernel)
def s11d5_185:=s11s 40 [0x1e784397c2d4c25e28e8216f977a1a342c7fa128fe24f8c4a813744853d0489970b14fb85d8c1af4225f27dadc3f0481970e15e8deadc2b53e136bd0b94f85fbe5be838fc734faf82851a0a87465b91bb3036a59808632f81f27a6e697697bfb97df084a6e6ea96e97bed035f]
set_option maxHeartbeats 0 in
theorem s11l5_185:s11L5 s11d5_185:=s11g5 (s11h 15 2069 [0x1340e200e202621ae01ad81319094262131]) (by decide+kernel)
def s11d5_186:=s11s 40 [0x1a220fa6042ae7c7b899bd1f43f24160265c60a6ce927d36245e0ba0a3e37493e98d2d2f7f6b13704c78c5acc3b46a46153d7f92be9181853e1f69720504523eb172045c523b04b98fd0f308bc131e3172d698e5d17821855c7c75e78989843e098f1829ab79f493e9b222f04a785a8c147eb]
set_option maxHeartbeats 0 in
theorem s11l5_186:s11L5 s11d5_186:=s11g5 (s11h 53 2073 [0x33118a6ed3da64a5648712435f029701e6383fb5a9cd661849b6284c67d086c6f3a4da610985301acedb54437036d5d98ecc7dfef4d996ccb]) (by decide+kernel)
def s11d5_187:=s11s 40 [0x10b14d5862926b487f81570489c3858b1ee0535631a97844b1fc9958240e1c2b4531e316af7f6b0b744c54c68c40c28c38a7a618ab8439f0a1f2ca4c094f31c10e86f7eb4c3167307c281a92be93021d3183e3da2dd2046968b42ae82dd148fac15742008a7b]
set_option maxHeartbeats 0 in
theorem s11l5_187:s11L5 s11d5_187:=s11g5 (s11h 59 1493 [0x130f5e1056104c18920881ebc20a420ac620a820a4620a0644138c41204130c4118c3209462090208c1b4822082203e930d30d3592059cd5a7453323d483ed9c4109d6f3a491e]) (by decide+kernel)
def s11d5_188:=s11s 40 [0x2ccba059d314187d5aa98fc29d05b52f1af14d5862a3c04c14cfb48bc17070e6b6c13763c39d835acb4b380860a3f16f063053add2c54e0860a3f0eb12f7f763c425a7d1363d7145327767d21828fc2f83020d8f7c718c3e161baa4f0871828fa5a67fb6f]
set_option maxHeartbeats 0 in
theorem s11l5_188:s11L5 s11d5_188:=s11g5 (s11h 85 2092 [0x43198c2642464b294d664b2d00bc0286ca0e7a52596805487b329221fb9ae987de6492b7bf8f926a5358cd6da0d5a5359d00b41ab6835a0d442631a055aaf150f94c12d23ebdfb7bf8f9b918bcea63efda4728c8e51ddea378a91aa2d6]) (by decide+kernel)
def s11d5_189:=s11s 40 [0x748f9461c30c78d4d247d544c2bdff42d11da1c7c523eb08ed0756291d8223b63d1f55ef3d2e4c21f4af60265c60a6ccc064a2f041da28f8d843a7cc331a2f2cc2e7e0c3df1cb30131fc1a712318d5aa9a602bcb30435331fa2a890e12f40598fd8979660699463fe1260a16f]
set_option maxHeartbeats 0 in
theorem s11l5_189:s11L5 s11d5_189:=s11g5 (s11h 29 2103 [0x1ac1f18e7d56e92135d6f3d1cbc6245b83fce4955192aa38c463]) (by decide+kernel)
def s11d5_190:=s11s 40 [0x58a9c10c147e1d625eaaac78ccb4fa32c7b908a64f618e983186e6c39960d4b200527d214e2dd9e10e3051f8bd1741bb47ff4bc42c53567beaf0c54b487c12270e162c7b86ac2258fe4cac120147e1c5152f0ad14c78af9bdfd98588143328dd131531a1a918407cf]
set_option maxHeartbeats 0 in
theorem s11l5_190:s11L5 s11d5_190:=s11g5 (s11h 53 2105 [0x131887f02504b460fb14d83e399ad861f0f8f44516ebeabe0f87d926099b960fb09cd99613160fb07d83e316]) (by decide+kernel)
def s11d5_191:=s11s 40 [0xcd418357b608930c7e8d8ded0131fc907052f052981728f0bf41bf4bce0263c3fd07352f54d39c18d5934a07d9857a418fd5550127ce0d4a2f1af14d5862a3c04c14cfb48bc15870e32ec78ffb3b35a34ec3cb380860a3e96f063053acc2c67]
set_option maxHeartbeats 0 in
theorem s11l5_191:s11L5 s11d5_191:=s11g5 (s11h 64 1450 [0x383ec792c7ca3b07c84b061fe0f90441094109433707d21d884913554d0f908e0d9884605b70f359015985bb05b7383e41e8424041101f6210862120210461e8420f02114211c211821102114211020fc20f81]) (by decide+kernel)
def s11d5_192:=s11s 40 [0x15f418b2fbc14db7831ae10eb11f1af42c94be00d9b99998312c12104c7e6412157ba1a753a04c78c0a0dea19ea5e0821587728f2314bcb30131ee9671810ad5a41a604bc11ccb1e8feaf74aaaa1a904c78cc95e2a6618f80327cc02547cf]
set_option maxHeartbeats 0 in
theorem s11l5_192:s11L5 s11d5_192:=s11g5 (s11h 55 1209 [0x4366c3fb641f04160387f16900fec2cf2ab3caa21f0fb0a88acc1f60f87c84e061f6e0ff16a22c2042689c3e42682bf8d8f8a8407d884c03e21f66]) (by decide+kernel)
def s11d5_193:=s11s 40 [0x33366162cb866b66112cbec66729a04d4ce20187e4614ec16d502c028f81650c3025828f976a015121c26c17e92063f47ca2029d3023ee0533631a8ff214cd8a2a0afa0c597de0a6dbc18d7a4b11a3a4fb814ad8438c6a1c6c9fe4295b087145438c8a5f]
set_option maxHeartbeats 0 in
theorem s11l5_193:s11L5 s11d5_193:=s11g5 (s11h 43 2083 [0x3fc94b25ac98b26a909e4d0b272c9eb3428dcc59457e61fc843083025256cd0a41c8d4cde20fc20bcce3a055269a15993d96d61]) (by decide+kernel)
def s11d5_194:=s11s 40 [0x34843f0c565a636d010c149c4c29d03ed08dd301765980960a3e367be9b856b2e812c3af14d3adba202a6e646c48114cb971a6ea12c11965ff303a4534e5a68b064309c508a2889e814e84d281f682da846e9593012c44d437dce6614d4c11ad0c147d7]
set_option maxHeartbeats 0 in
theorem s11l5_194:s11L5 s11d5_194:=s11g5 (s11h 60 1491 [0x188470835063b08460834063c0dc8f500c8c67e6f3908a106607f18ec211020c818f01840216421606b485a085708561a42a842a0429842903b4859085803f8c8570856062ec842a832150190a610a47d0a428842802ee82ee04281d20c4e1]) (by decide+kernel)
def s11d5_195:=s11s 40 [0x446c08956f92a5561da295b0897483e336e0a98a68e08d69811281977ee1ea97f265609134740e155ec60708a6101851410a3e5f4947e7be512f1a140b743e090143f0e6068f8ae9465cdb4526e15a81a62be82a7149a460faab8a65d944b70417e28f8b9c3df45e1fea5ce02407e1c32c5276c9e5b820a1147d7]
set_option maxHeartbeats 0 in
theorem s11l5_195:s11L5 s11d5_195:=s11g5 (s11h 58 1962 [0x217c1ef8217865d20981f40e4c987c7085d085d07d138817083a07d0399ac41b83e4efaa8bc83c0441555c01532aaa9884f084b1753485c0642d842503d60a92a661]) (by decide+kernel)
def s11d5_196:=s11s 40 [0x1a521f855b068c10a3e1e33682a656b7201237a2d090a1f0460f314c0235a44cbb8e8a439289f0489c9858f4536152d99666df4dfcc10a56dc10fca76f570489c9858b0435c31b0412e28f97d270fdc0a547d5b8288c55a203cd0e951f08944a5cb3010a56f9114a8a7b]
set_option maxHeartbeats 0 in
theorem s11l5_196:s11L5 s11d5_196:=s11g5 (s11h 76 2107 [0x31be43304288c4329dd214021982194ef7ebdeefca803e1007c10c810c6129a1148e56272864301402b500ad402e591272432043184310430811a892485d1b1c90c410c2149969485d27f569fd4860182331bfcefca1bd82525885f085e12649b94f191]) (by decide+kernel)
def s11d5_197:=s11s 40 [0x4b8fb815163e5f4e47e1128fb42ccb8e0af42157667abd0ad4fba5b85c97f00dfaf74dc7e1f3813d66755b4bf4d4bf804bd3b6655594bf4cd3e68eb72054ec1051b2e1d69f40943af57e6c09d853aada5e5af817ba623f323c08f87daaca5ec2ebd4814ffc5becc0bbd2f3f730403af74b4695bf]
set_option maxHeartbeats 0 in
theorem s11l5_197:s11L5 s11d5_197:=s11g5 (s11h 25 1425 [0x265c98867086705009e2ee4cbb3a4cde76]) (by decide+kernel)
def s11d5_198:=s11s 40 [0x935153e70b5d2f1839e9d9d7a2ae853a5e89231370a70cd57ae483e5981a61f6c7ea1944bde07d8f9b2eb929a824f9461c18a7991853a01242a7dc0fb6f55d1f9098c4dc3ef625fa7e311f2d72374f54253f012af1190a747c3eff203a429d2f125419fc0b7d3d1a761fee66604cdee5d858e05f]
set_option maxHeartbeats 0 in
theorem s11l5_198:s11L5 s11d5_198:=s11g5 (s11h 32 2152 [0xe67d90078047267664b8263def1f70f38d767e4de760cfe]) (by decide+kernel)
def s11d5_199:=s11s 40 [0xa042b2b31d53a1a765c604621d10fca6e598099754c40d3856b034dd0c3e5f5247e4fa854e4f9418a785ca16790ca1f1824ab39c52b45e6b6c2e7e0cb99690c22952dcb301706173859c3f054c9ce091b2b41c193842ad6702e58f7f619697e22ccbaa78c46e2a660414ea79cd476f]
set_option maxHeartbeats 0 in
theorem s11l5_199:s11L5 s11d5_199:=s11g5 (s11h 20 2127 [0x869086926d561d3708c69a38d8636e]) (by decide+kernel)
def s11d5_200:=s11s 40 [0x6a88fc1405a1f153536156e0d1ee716156c1a304c3c66cd98c3370c49f1b05a9e87f30908c3e6e02c3f0ab60d1ee6ac2ad068d5e5e2313b0b1410d21747d94448d1d8c19661a35c3cd0e949f1c11858f8b911a04493ed0c38e5957181ea9bb27842aef5346a587e30495a752b28978d0a05ba1f5459c389194187eb]
set_option maxHeartbeats 0 in
theorem s11l5_200:s11L5 s11d5_200:=s11g5 (s11h 19 2154 [0x4cd484d866a7847e61c1cb072c3ca13661]) (by decide+kernel)
def s11d5_201:=s11s 40 [0x1883253725941394bd4f71406a028531335addc0f95cb4699a51c9c83e542d0590126aaa6a9a2afa1b3a7cc1c8453755f43672f8bb957a372ca0f955f53ce157a5ecd24d942d1f0cb2bc1283e4d9d8f2af2897850908a6e1f24b29e9b3a7c844b1157a6e1f22729e9d6a1de90c33f77]
set_option maxHeartbeats 0 in
theorem s11l5_201:s11L5 s11d5_201:=s11g5 (s11h 42 2156 [0x1990d1cd99304f867cc20702078c2c29826bb388c4611d1efe19b0b67166]) (by decide+kernel)
def s11d5_202:=s11s 40 [0x263f8303fc285a7553238ac297850f04dcb2024f9c1bc964b32e19657820a163c964a22fd5924163d72dd4f8dea0dde25bb368ff8207fadd2e7120b20244a1424147f11655c4e603d3dd574793c484a1424117c5dcb2af887553b1774f14f432d5e173893e1962fc417e80c90a177]
set_option maxHeartbeats 0 in
theorem s11l5_202:s11L5 s11d5_202:=s11g5 (s11h 47 2162 [0xbd970274330b304ca6c999321d8409040a04a6cc3ec3ff06b48620682932434876]) (by decide+kernel)
def s11d5_203:=s11s 40 [0xe83fd3727d41f321631c0bf4273e0702a04e62c0a9ee49b0cda9f999cd0acbb91f6c702afd5b1fab1a336a337a2b0aecb2024671481147ab1a336a337a2b0a40aa409a5e70b31fc103fcaf8110cb53ce2b1a2f04c6716c1967c7b379fb5f7416e09b1f07be39c0a12c7cf]
set_option maxHeartbeats 0 in
theorem s11l5_203:s11L5 s11d5_203:=s11g5 (s11h 58 315 [0x190d337bd37bc764cc99310f8310f610f426621e464cc99310f0264c43b893067a6f790ec2426102080c4369c31]) (by decide+kernel)
def s11d5_204:=s11s 40 [0x5c864b05981a637ec7c09a5e13637e50f96b1391c4a34bdeb95493e0b832e6b7611fec5e82e0cb9adb84173942a0b2173996a1fd8083fcf8beb092248be5985cea98f2e54bcb31ef8e0986b6c2e741c0f81c2cc787fa5fabe71804cd5d405367c01042a9e708c51b0a6d17ab398e070963e1ff11d7077]
set_option maxHeartbeats 0 in
theorem s11l5_204:s11L5 s11d5_204:=s11g5 (s11h 26 2173 [0x486c9a9349986a6a2884c63359bcad612f17ea13597ca2cd]) (by decide+kernel)
def s11d5_205:=s11s 40 [0x3a505c84da9e507cd0e8bee82e4a30b3c32d02cc04c42762abb02b581a6c7fc63a0bf69d58d120ca25ee82fd3755708546b1a164f9437a29a13a09f53e196af1f325c2e5859e17e50f87bfea7fe23a0c94dc55c92bfa20b117aa1b5a12a3e196af27d2fbd70c91f35f]
set_option maxHeartbeats 0 in
theorem s11l5_205:s11L5 s11d5_205:=s11g5 (s11h 32 2179 [0x315c234c34c869308d61319ac3ebac3187fac3]) (by decide+kernel)
def s11d5_206:=s11s 40 [0x2c8091c5d35ad3e94a332811536d4dc2dc26d1fd694bc26c60ca1f2d0ad19940ae84da034d3ff06653721309b4f46649d1b6a6e1363029eeb3a7ca13ea1d05bb0574a301a6ea51f004c6710cb63d5848a40aa5e15a81a68ff88e9026c32d2f7af4d654443e68704173b11f1f3472f405cfc287cf]
set_option maxHeartbeats 0 in
theorem s11l5_206:s11L5 s11d5_206:=s11g5 (s11h 63 2185 [0x1841b041c1988254c13149bc554dc20c9e32f17b2f7b2f7acd32f784de63339cce26286932143b264c90c46934c23]) (by decide+kernel)
def s11d5_207:=s11s 40 [0xd321347cdfd5e5628f98eb069d85980953034ec04818f279437d578dea0ddadc4dd3e1ce4e86b53d2c8090c75069cbe302c6e9eeb6a279ba418e908a8d3a3ee84bd3b11562147ae9529e15a30280b74fbd715d17dd2a53c34c6050e8c851f2132b54f51ffe26e56a3029ec0ba23fba77]
set_option maxHeartbeats 0 in
theorem s11l5_207:s11L5 s11d5_207:=s11g5 (s11h 52 2190 [0x2cc5f297b17cac1363195843fc1f01183b57b51f1048105009c7d83edc0219ddf90a02181b682c98269c7c33106409b21616]) (by decide+kernel)
def s11d5_208:=s11s 40 [0x7028d868d9e9b93305ba3e3428d82dd5300848d8f4bf4bc60cb30088bd4f29aee8bd51663c3348bd2f6c16e8120410ac7918a5e586a0e104c7c0c9457eba87e15a246914d7363c2dc5f15d54a0c1945360d322f547c3cb2024d714d6f44792213321405b97fe117a5e42615a8f8aefc57]
set_option maxHeartbeats 0 in
theorem s11l5_208:s11L5 s11d5_208:=s11g5 (s11h 69 2194 [0x1ef610844c9bce54cddef612702f9ea2100c3a6098cd6c2904fcd5107c6198daea2458283ec985265984c7ca5107864ddf0b04dbbe487637e1]) (by decide+kernel)
def s11d5_209:=s11s 40 [0x3c69b29eebd97f66bca6e8130d01ea97a0e4d5891a0669ef61dca3e46282929829eec81b4042a6c6754ec3843c50590122b391319161a7c98cc2d3b56721e32c340242c34f8f195ba764ea770e10f54bcb0d3e4c610a9d870918a7a5869f2632d856e9d8708a4a7a6fae1077a89468a5e512f0b70ab4f]
set_option maxHeartbeats 0 in
theorem s11l5_209:s11L5 s11d5_209:=s11g5 (s11h 37 1058 [0x4508c99bb988a0089f08a00644e82450c44f836622784c44e844e89a889c192f7a6226c13341]) (by decide+kernel)
def s11d5_210:=s11s 40 [0x44a053f9207687aabd3147e1e640481c1f1e1ea5fafe0f8cdb054d8fdcccc099b5c74f8a9abf32ec2253fc977afa10a82c8090ee517a48c50b8e811f0f52bf9042b56906812f0cd085477b99981337b9332ec227627d30c7fc8b6076a76590117c5260753d57f2fec1b577]
set_option maxHeartbeats 0 in
theorem s11l5_210:s11L5 s11d5_210:=s11g5 (s11h 37 449 [0x6e10a0217461f262288228c0f91461144109c707d9df66f974427393322f6e09ac228407381]) (by decide+kernel)
def s11d5_211:=s11s 40 [0x44b847c3cd521fdb927a7764faa2cc7879a7fa238e49d962569d854079a7dc076a3b04702a0a9a0dc7c3e094121fcc8066cf878282347d01c0abe0944118fe085130d131483d607d1bb40f3407c164048f82144c344c5481f4d834d8157911a04491a07a963e1e98a5796602320e44467cf]
set_option maxHeartbeats 0 in
theorem s11l5_211:s11L5 s11d5_211:=s11g5 (s11h 34 2212 [0x331bea8476e0f8cd97714fba83ecc9826cc9932661]) (by decide+kernel)
def s11d5_212:=s11s 40 [0x4b907a3d0f344c166026058b0435c2a3e0091302c504351fd11c204b87aa130d525ee048d3b2c497fb1a87dc091b56aa6a902461eaaf691a5362d3fd11c2ec5748334c0d0588bbd0d950ad08d29f4c52bdc2a5ac3343d52f82d482b482948274d894d870f34044f45f]
set_option maxHeartbeats 0 in
theorem s11l5_212:s11L5 s11d5_212:=s11g5 (s11h 26 1067 [0x22901f4822901db2d566e133c161b37fc2b70ec99326]) (by decide+kernel)
def s11d5_213:=s11s 40 [0x37f7097ec8a41493fb99981337b9332ec4dd3e1ce4e06b53d2c808be41ec129eae097dc084a6e2debd69eec7a7d7156e1e6e10162821a41e8f94c997a7acefd13b32f20f4f60bd19ddc276590127d08473d3b049f16f2f14ec5456e1e612e81cf20b12f14086a7fa0e7a7653212e9e8e79382f17b]
set_option maxHeartbeats 0 in
theorem s11l5_213:s11L5 s11d5_213:=s11g5 (s11h 21 1069 [0xc2de82de8c24a845404540c32d8988a6188a708a605920cf6]) (by decide+kernel)
def s11d5_214:=s11s 40 [0x153405bb054f724156c1a3679602ac74d82a5dca055821753e0ad6336c79eebe156c1a3dca7e617547dd055ee63db0ba8c4b3aa1bb90fe61212353e3a1562eaafd991b2e3f82d20504e8dc41e7990fee666e8cdc15a6ca8247f3744ecb2024d932299283140f3e880b1410d2995f]
set_option maxHeartbeats 0 in
theorem s11l5_214:s11L5 s11d5_214:=s11g5 (s11h 55 2217 [0x1c9bef7fbd330fd750a440a50077810c829b377be14c9ebec28862052a03ba7bc43002923dd542c53433183bc2e15b2643b498ac98476]) (by decide+kernel)
def s11d5_215:=s11s 35 [0x1b9a372c6e48dc71b8a370c6e08dbf1b7a3fdbb3ad57edc8db71b6a36cc6d88daf1b5a3f19f44b5eed58da91b4e36946d18ff6851319fabf67c7e67ea5a9b885a25af76747e53a96ab7d9b1f9c0ee43ee66c74c4c90ab047cf]
set_option maxHeartbeats 0 in
theorem s11l5_215:s11L5 s11d5_215:=s11g5 (s11h 28 1239 [0x6643b24c02305d8ba64d22bc622bce2fef22706622b8226c1]) (by decide+kernel)
def s11_d_5:=(((((((s11d5_0++(s11d5_1++s11d5_2))++(s11d5_3++(s11d5_4++s11d5_5)))++((s11d5_6++(s11d5_7++s11d5_8))++((s11d5_9++s11d5_10)++(s11d5_11++s11d5_12))))++(((s11d5_13++(s11d5_14++s11d5_15))++((s11d5_16++s11d5_17)++(s11d5_18++s11d5_19)))++((s11d5_20++(s11d5_21++s11d5_22))++((s11d5_23++s11d5_24)++(s11d5_25++s11d5_26)))))++((((s11d5_27++(s11d5_28++s11d5_29))++(s11d5_30++(s11d5_31++s11d5_32)))++((s11d5_33++(s11d5_34++s11d5_35))++((s11d5_36++s11d5_37)++(s11d5_38++s11d5_39))))++(((s11d5_40++(s11d5_41++s11d5_42))++((s11d5_43++s11d5_44)++(s11d5_45++s11d5_46)))++((s11d5_47++(s11d5_48++s11d5_49))++((s11d5_50++s11d5_51)++(s11d5_52++s11d5_53))))))++(((((s11d5_54++(s11d5_55++s11d5_56))++(s11d5_57++(s11d5_58++s11d5_59)))++((s11d5_60++(s11d5_61++s11d5_62))++((s11d5_63++s11d5_64)++(s11d5_65++s11d5_66))))++(((s11d5_67++(s11d5_68++s11d5_69))++((s11d5_70++s11d5_71)++(s11d5_72++s11d5_73)))++((s11d5_74++(s11d5_75++s11d5_76))++((s11d5_77++s11d5_78)++(s11d5_79++s11d5_80)))))++((((s11d5_81++(s11d5_82++s11d5_83))++(s11d5_84++(s11d5_85++s11d5_86)))++((s11d5_87++(s11d5_88++s11d5_89))++((s11d5_90++s11d5_91)++(s11d5_92++s11d5_93))))++(((s11d5_94++(s11d5_95++s11d5_96))++((s11d5_97++s11d5_98)++(s11d5_99++s11d5_100)))++((s11d5_101++(s11d5_102++s11d5_103))++((s11d5_104++s11d5_105)++(s11d5_106++s11d5_107)))))))++((((((s11d5_108++(s11d5_109++s11d5_110))++(s11d5_111++(s11d5_112++s11d5_113)))++((s11d5_114++(s11d5_115++s11d5_116))++((s11d5_117++s11d5_118)++(s11d5_119++s11d5_120))))++(((s11d5_121++(s11d5_122++s11d5_123))++((s11d5_124++s11d5_125)++(s11d5_126++s11d5_127)))++((s11d5_128++(s11d5_129++s11d5_130))++((s11d5_131++s11d5_132)++(s11d5_133++s11d5_134)))))++((((s11d5_135++(s11d5_136++s11d5_137))++(s11d5_138++(s11d5_139++s11d5_140)))++((s11d5_141++(s11d5_142++s11d5_143))++((s11d5_144++s11d5_145)++(s11d5_146++s11d5_147))))++(((s11d5_148++(s11d5_149++s11d5_150))++((s11d5_151++s11d5_152)++(s11d5_153++s11d5_154)))++((s11d5_155++(s11d5_156++s11d5_157))++((s11d5_158++s11d5_159)++(s11d5_160++s11d5_161))))))++(((((s11d5_162++(s11d5_163++s11d5_164))++(s11d5_165++(s11d5_166++s11d5_167)))++((s11d5_168++(s11d5_169++s11d5_170))++((s11d5_171++s11d5_172)++(s11d5_173++s11d5_174))))++(((s11d5_175++(s11d5_176++s11d5_177))++((s11d5_178++s11d5_179)++(s11d5_180++s11d5_181)))++((s11d5_182++(s11d5_183++s11d5_184))++((s11d5_185++s11d5_186)++(s11d5_187++s11d5_188)))))++((((s11d5_189++(s11d5_190++s11d5_191))++(s11d5_192++(s11d5_193++s11d5_194)))++((s11d5_195++(s11d5_196++s11d5_197))++((s11d5_198++s11d5_199)++(s11d5_200++s11d5_201))))++(((s11d5_202++(s11d5_203++s11d5_204))++((s11d5_205++s11d5_206)++(s11d5_207++s11d5_208)))++((s11d5_209++(s11d5_210++s11d5_211))++((s11d5_212++s11d5_213)++(s11d5_214++s11d5_215))))))))
theorem s11_l_5:s11L5 s11_d_5:=(LA (LA (LA (LA (LA (LA (LA s11l5_0 (LA s11l5_1 s11l5_2)) (LA s11l5_3 (LA s11l5_4 s11l5_5))) (LA (LA s11l5_6 (LA s11l5_7 s11l5_8)) (LA (LA s11l5_9 s11l5_10) (LA s11l5_11 s11l5_12)))) (LA (LA (LA s11l5_13 (LA s11l5_14 s11l5_15)) (LA (LA s11l5_16 s11l5_17) (LA s11l5_18 s11l5_19))) (LA (LA s11l5_20 (LA s11l5_21 s11l5_22)) (LA (LA s11l5_23 s11l5_24) (LA s11l5_25 s11l5_26))))) (LA (LA (LA (LA s11l5_27 (LA s11l5_28 s11l5_29)) (LA s11l5_30 (LA s11l5_31 s11l5_32))) (LA (LA s11l5_33 (LA s11l5_34 s11l5_35)) (LA (LA s11l5_36 s11l5_37) (LA s11l5_38 s11l5_39)))) (LA (LA (LA s11l5_40 (LA s11l5_41 s11l5_42)) (LA (LA s11l5_43 s11l5_44) (LA s11l5_45 s11l5_46))) (LA (LA s11l5_47 (LA s11l5_48 s11l5_49)) (LA (LA s11l5_50 s11l5_51) (LA s11l5_52 s11l5_53)))))) (LA (LA (LA (LA (LA s11l5_54 (LA s11l5_55 s11l5_56)) (LA s11l5_57 (LA s11l5_58 s11l5_59))) (LA (LA s11l5_60 (LA s11l5_61 s11l5_62)) (LA (LA s11l5_63 s11l5_64) (LA s11l5_65 s11l5_66)))) (LA (LA (LA s11l5_67 (LA s11l5_68 s11l5_69)) (LA (LA s11l5_70 s11l5_71) (LA s11l5_72 s11l5_73))) (LA (LA s11l5_74 (LA s11l5_75 s11l5_76)) (LA (LA s11l5_77 s11l5_78) (LA s11l5_79 s11l5_80))))) (LA (LA (LA (LA s11l5_81 (LA s11l5_82 s11l5_83)) (LA s11l5_84 (LA s11l5_85 s11l5_86))) (LA (LA s11l5_87 (LA s11l5_88 s11l5_89)) (LA (LA s11l5_90 s11l5_91) (LA s11l5_92 s11l5_93)))) (LA (LA (LA s11l5_94 (LA s11l5_95 s11l5_96)) (LA (LA s11l5_97 s11l5_98) (LA s11l5_99 s11l5_100))) (LA (LA s11l5_101 (LA s11l5_102 s11l5_103)) (LA (LA s11l5_104 s11l5_105) (LA s11l5_106 s11l5_107))))))) (LA (LA (LA (LA (LA (LA s11l5_108 (LA s11l5_109 s11l5_110)) (LA s11l5_111 (LA s11l5_112 s11l5_113))) (LA (LA s11l5_114 (LA s11l5_115 s11l5_116)) (LA (LA s11l5_117 s11l5_118) (LA s11l5_119 s11l5_120)))) (LA (LA (LA s11l5_121 (LA s11l5_122 s11l5_123)) (LA (LA s11l5_124 s11l5_125) (LA s11l5_126 s11l5_127))) (LA (LA s11l5_128 (LA s11l5_129 s11l5_130)) (LA (LA s11l5_131 s11l5_132) (LA s11l5_133 s11l5_134))))) (LA (LA (LA (LA s11l5_135 (LA s11l5_136 s11l5_137)) (LA s11l5_138 (LA s11l5_139 s11l5_140))) (LA (LA s11l5_141 (LA s11l5_142 s11l5_143)) (LA (LA s11l5_144 s11l5_145) (LA s11l5_146 s11l5_147)))) (LA (LA (LA s11l5_148 (LA s11l5_149 s11l5_150)) (LA (LA s11l5_151 s11l5_152) (LA s11l5_153 s11l5_154))) (LA (LA s11l5_155 (LA s11l5_156 s11l5_157)) (LA (LA s11l5_158 s11l5_159) (LA s11l5_160 s11l5_161)))))) (LA (LA (LA (LA (LA s11l5_162 (LA s11l5_163 s11l5_164)) (LA s11l5_165 (LA s11l5_166 s11l5_167))) (LA (LA s11l5_168 (LA s11l5_169 s11l5_170)) (LA (LA s11l5_171 s11l5_172) (LA s11l5_173 s11l5_174)))) (LA (LA (LA s11l5_175 (LA s11l5_176 s11l5_177)) (LA (LA s11l5_178 s11l5_179) (LA s11l5_180 s11l5_181))) (LA (LA s11l5_182 (LA s11l5_183 s11l5_184)) (LA (LA s11l5_185 s11l5_186) (LA s11l5_187 s11l5_188))))) (LA (LA (LA (LA s11l5_189 (LA s11l5_190 s11l5_191)) (LA s11l5_192 (LA s11l5_193 s11l5_194))) (LA (LA s11l5_195 (LA s11l5_196 s11l5_197)) (LA (LA s11l5_198 s11l5_199) (LA s11l5_200 s11l5_201)))) (LA (LA (LA s11l5_202 (LA s11l5_203 s11l5_204)) (LA (LA s11l5_205 s11l5_206) (LA s11l5_207 s11l5_208))) (LA (LA s11l5_209 (LA s11l5_210 s11l5_211)) (LA (LA s11l5_212 s11l5_213) (LA s11l5_214 s11l5_215))))))))
def s11_x_5:=toC256 s11_d_5
abbrev s11L6:=LevelN true s11_T 6
theorem s11g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s11_T 5 81 0x3fff 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s11_PM s11_QM s11_C16 s11_x_5 Wp hs=true):s11L6 Wp:=levelStep_fast (nx:=s11_x_5) hs s11_cfg s11_l_5 rfl h
def s11d6_0:=s11s 40 [0x34b71634f9d8a205afdeb824fbf744bf7ee810a2362bcb91a34bf7ee317efdc52fdfb805fbf71c7f7eb78327a093e89102144188017e197a1ba411a09d208b83518820518fc9107d]
set_option maxHeartbeats 0 in
theorem s11l6_0:s11L6 s11d6_0:=s11g6 (s11h 425 84 [0x4f52bb07a616b62be989118f2b769798f4862db6dcb4c7a5a14287a63f31ec56b5f6b5c7e2b5f6b36996949f919e2d2c342c2d11d853268b2e4af94da1ff7b6afe3feddbd8ad61fac671fbccbfa0fe3f378d7f4afa64d61d27e6d76dc43f4de8c585dd8749d72ea776a57615ae9f8536934debef62c2db7b8749f93547f0f62b,0xa693c8b56993b3e73852bb1e7e23329a2f22d812972e7e2fe53773e393212c25bb5b09c9121290d6cd6b6a99118b6271fbba8948574948d6564d4b0e93f26d26b298f1189896949b76131e927dd6b2b3cb67930f0b7a4e6dd2f716d664a6dd54b462936553cc996b875d42eed49e316c792cbba6166f452f858534edda6b6ace,0x2d64ad918f2b76bc98f1d76cd9190f2d2624fcaa96730e5b4c394c9d9f59b795afa4d2e5cfc26e25767a494af92f312576cda7e1e524f4a395f2d662cc498b2862ca67d]) (by decide+kernel)
def s11d6_1:=s11s 40 [0x50f1fa220bd40af0c11f9446caf1882900105e8e4fca2365b92aa5e0cd173d242051addeb824fbf744bf40b7288d97e311fb8a5f8041cb72554fc19861a352100061a7e2c6973b1440b4288d8af2e77]
set_option maxHeartbeats 0 in
theorem s11l6_1:s11L6 s11d6_1:=s11g6 (s11h 437 152 [0x32841ebb5dccfa6d763a61819a36ceec3a4eb875d6bba0330e64c0659c9860650df5330192770190743dbcbb0288030089817a1494063056533e06309a605c8d02e0031ce7e063006300628809d00b41a5a580c513014201781795cfa6818834c0c3009d063a0280480c200c11a6246060004f8c667993017e017c2e5d42eed,0x719cd406811fcbb406600649cc980d800c9172ed2033441fcc9b99f6c0d500e21acfb36972d7d2038064d03844bb9f40700b99670354037ce037861f2681ba3265c06e0c9ab901b672eab7e1819e265c06d006c8b99dfad03601a7b6901ae2eb01ac01aa701a8301a601a43019c24d6fac0689cc901a028f4d4b9019e019c257,0xa649a0561cc07f0980f800ed173e9a07e8078007e007a031d01ee2407d807d0d03e403e003dc03d84c07a807a0bb03cc480f2137b4c07880780077807600770076880ec00eb1203a84d6640738b9f4d406a80749c93237ecd03a0e407200670daef9b80d500e21acfae039c499340e1392ba4c07300728b5d1b81c826dbd4cc0,0x9701fc726f7326d33e081880f001021bcfc101010017203d003fc68c7407c83]) (by decide+kernel)
def s11d6_2:=s11s 40 [0x1719d1055120af63aacc64c60498ea030a30630012a87c709096a7a891021446c8310520041c34a8f82478c414801072bc620a4008385953f048f511450f40c141882900105e8e57a88bf]
set_option maxHeartbeats 0 in
theorem s11l6_2:s11L6 s11d6_2:=s11g6 (s11h 385 257 [0xbd3067a60cf408c83a61d02300e997608a00888085808388117133e08b88948b79f822e022e1cd6cca6d18e811312045804546fb82284cc1130110010a3b93022476cdbd0428b718222022037326043c04385cbad7740868467810c1810b102145b8214020c020a3410901083a08385241060105060821caddb1e82699f165cd,0x7026033733412a012f1b5cfa64d825c351bf4d5c812d39757bf3634f04b004ac5aebad49e6e0951ae09483a6da094009389743d9812639352049451fcc09200918090008e1ee0920091008f9dc9b9bd047cb71d30246024425718eba9dd3266b2e048460480408f96e08f808d8d04780474e8e9811c011b06add204686c78e98,0x5c5d055804d85afed5b82aa026a02a802a602a46bc1512dc14f014d014b3df8fd782a0029e7609a00a30bb053805340514b70530ed5b82960294028820524052040a38c0a30c0a280a20d40a180a1081410140013f013e013d3b04f0409d809d009c88138013701360135013401333b66e4da04a804c86a67c740980c9a09889,0xac00a800b08bb04ec04e8cfe09c895f058004e09fe1f82bc7b82ba02b847829e7415b015a2dc1593dc158014f01371205]) (by decide+kernel)
def s11d6_3:=s11s 40 [0x30bf7c9e803ccfd849c9f8257c00c5ede00a810fbd7000e5a3f04cf946edfcc00e6ec2957f093d7d504cea26206146366f5fd4630537afea01839818ec14d648506acc6cf155028d847e191e82675131012a87fd]
set_option maxHeartbeats 0 in
theorem s11l6_3:s11L6 s11d6_3:=s11g6 (s11h 368 327 [0x6d2bb82f81b6a6ba82e45bad7ccc505a03354167017b017a01791205e04672f7f8ffa0b300bb867a82b62ec17614782ea205d005cc05c8056cb746f05c43997a0b81d05bc3415bf9cea0ad80b680b7068a82da02ca1aeb6e816c016b1760b500b491f9aea0b400b380b300b29dcff055005901c99e2a0a982bb058c058805481,0xe02e002dc02d82ec1880186017f017c0d3535141950e259fe0ba00b586aaad7cd65065006303215760c980c900c880c580c800c7864a831c031a031803161c6a0bc80b78c0b50dd05f80628b70624f70620061405f8361417301872dc18601850d9548184147fd6060ce05f8b7060806041fe81801dfa0b489ba0bf80bf00be8,0xc290690f125f2f5034e34182017d052bf034c2d74ed56e8de0d21d40d28c0cf00d200c08c1edeb66f067405f040cc8b6614988a0d19c51adc929141a201a101a01033e25cb5f8e1cdd906782e95a9f1833a0338033627d675d3125b697ea8e5afcf8930d5769819a0199060cc16f1e924a5f2c657996c1971a0cb070a82f402e,0xfca6d89606c4e3258a8c1b0122c94b6506bc6f60d080d48c0c18a65ec834a07dbfa496ea827ad4f592e15760d700d68866dcb599ed25ca8c19d01ab102fe2a97f20d3840a97ea1e0d600d400bf0b3ab9812d982ad06ac06a0066c4528deb258cc19b93de48252f54c25afeadc1aa3a0b8881a901a8019f11c9bd6c]) (by decide+kernel)
def s11d6_4:=s11s 40 [0x402ff4322303304106f43750795027517246224146bf1b30fb85fb6097a888fbd6944cbf4089afd9511a40d1fd0146bfe23aa88d113944050a625f87ca7a099f28c6c31bb0a7416d1fea0cac7deb43da311f8267c60a6ecc546f]
set_option maxHeartbeats 0 in
theorem s11l6_4:s11L6 s11d6_4:=s11g6 (s11h 323 149 [0xb8018c00f800a101bc018b00f700a000f910376025a01ea01b6013c301ec24e07a0d813a2ec1ba01b7014d017301b91037077bad74ed5d0628061c053006dcb749b06244d06dcb70618048c0444036014f06d806d45d06c04fc0cd018516704880440106d0e067006d406d040c209702580c749c1b301b200da00d7009a05b1f,0xfc1c701c6192e683283038e026001c001647038c341c43b6064c5c07e80579c0589da6838a2064804bc603f0037802c0037c02b8607104c0de00d10b9f4d40e180581c0c880a705edcfb460c80b80fb10156031c2e07084860e08818f012e180fa01c000ac00dd00aa121a063806fc65c81be1a0c40092008a004e1c0de93fc1,0x3b6039e760ed00ec81f83b0341d512e5d83ae36707586edfa0ea8307505d83a628f4c81d21be83a203a0039e0db774c0de80db00d600d180cb00ca8816201321810200e200b901ce154b3e0e680b10980b800b615c83983016e267d3207284cf839632e6ae4cf839425c059881c71303940262301fe039201c201682d940e41c,0x1dab83b8363d81d01dd7760f000ef8d075c0778ec1dd01dc03f68]) (by decide+kernel)
def s11d6_5:=s11s 40 [0xa96f4b31f74131131531a310315b5bd09563eedc6082b038d833aa2415ec75598c98c0931d406146f6531fe4e3063003037582e2c09d6466f411263c25719f10540af4ac8c918107f]
set_option maxHeartbeats 0 in
theorem s11l6_5:s11L6 s11d6_5:=s11g6 (s11h 209 89 [0x7f007ec07e80fc1f701f301ec01ea01e801e601e43b8f07e407e007dcec1f63903ea7690d03e803e6240f90d07c407c007bc5d83dc03da03d8207ac6b414e01ea383f052807a40ffb07a00530eb41e73b07980fd703ca07fd83c8741e301de01d901e201dd33fa07500748ecffda57d9ad6e903c22e83ac03a27769aefda1b7,0xd9d84340432043003f803e03421733ff610300fc8307bc0858cffd8428041e040a03f0042a03ec77d84282084cefb084808440840077c075c083c07b85d841c041a03e803da5b84180416041404127be0fb8031810406fafe1038103010280fb8d840876101810100ed80e78ee1009dfbfd840007e0ec00ea9d07fc07f807f4,0x29844c044a041c03fe0c1f10a61121df610680ff011180fb0111011083088007f46087cec21e021d1a10e09a1]) (by decide+kernel)
def s11d6_6:=s11s 40 [0x77f7819bb7822633e1ca81265fbeb8224c784ae33e20a4202bd1c255902172300e08425091597efddefc9326dd81fdfbb7f8880dbbc10fb488c17ef043ecd27e31801b7d0a101940d1606792207fd]
set_option maxHeartbeats 0 in
theorem s11l6_6:s11L6 s11d6_6:=s11g6 (s11h 344 551 [0xb75ebed947f6bc7b651edced8aec5478ace49e9432b25c4a426e904bb8ac84a3969298dfad64dd66e7e6a3d3756ee4e51cad7af1eb712325253cc7f26f5e3db5bf6bc5b2529dda63ee2b5acc794a493b71f715ae3fdc57a66dfbb25374576fbe475eb59cfa269dc7669b1faf5b576e3129acdddbee2d5ae8a6ad6bee3f1e14d1,0x4b76b65867a5b2195b2becdc9194f26656de644d592994a65ef93f5fe524cca194b2b2456cc09a922b6f253aba98f32265cae6ca75752524f4a9915daa97b2932b97d2ddad965e96cb492de583fb761d275cbaadfb39696c3f485749c51ad44b63f4857634a57615ae9f8564bba69b7378f475ecaec2b5d3b3797529927931ed,0x42bb78a94be52c97a3152b6efdad2b95f3c582960bdae332be50c8a596330268ca4c9a59]) (by decide+kernel)
def s11d6_7:=s11s 40 [0xf09f08b409122420a8e120f94fde120af6beb232460512027efec27d7efec3053f885157beb8224c784ae33e20a815ebf7eef7e49931b4060c6000cdb86391214d470913e460193f7f6eff2032893c7b]
set_option maxHeartbeats 0 in
theorem s11l6_7:s11L6 s11d6_7:=s11g6 (s11h 322 657 [0xaa5a7ccf1a94b3cb3af85930a4cb8596753b329a5118a84dd744dc489551ff4dc6acf193b2b926648d5545348f4a3951fd9d99dcd55ee527e73c96b73e2f2ba287fdcda5e5265aed0bff65b0f21bfec2b59bad74eba93bfc969b8a7768bbc7fdf53da16feee2c2db44dc585dce71e2315b5762a3c577f66fa2c2b6164d96ca3d,0x2b47389f1393c94f2567ca693a9b762cffda7db67498dffe4b92be7ca8e992cf7fb7c9a9d769a90a6d9a4d33cfd53e98e98dc56997d11cf4c39c5b85714da6973e2b391479f13894ea548dfac669a319a68a4c2b94d4dd53755189333c92574922b133322482ca6a4e57ff1994925ea6691baa8fcaa94ba26cdd9b]) (by decide+kernel)
def s11d6_8:=s11s 40 [0x6ff80dbca61c60c5ec00a6dde007e844fc02857a598094482558f095c67c415038d067502bd192302fe530e31fec00e6dc29508549dfc90e187dbb84907162a1efc70a4f6482bdafac8c9182402fc968287ef]
set_option maxHeartbeats 0 in
theorem s11l6_8:s11L6 s11d6_8:=s11g6 (s11h 242 599 [0x5c40c2f1382f002ef1b0bb88f2f4c174016e887c3e0bb40bb00bac0ba80b84482e023c2e93385d0705ce0c2e613e172816d817201718cbb0b884c1709dc170016f816f19c2dd1bb7e904a3e0b64416e016c816d8d375ae9dbadbb9b85b43782d93869ebb0b6051e3e0b5c49833d304c605560e987416b03a664ae5548f0e9926,0x604670c506fa30c4c0c480c440c40637861e20c382e186818601858185018494243080307026c03060305030403030302150909b055ffa1489d860206001bc2ff28484d805fc05fa05f8742fb02fa02f92bfa6fa9905f05bf42f702f608850ba4370bd4e0bb40bd0e0b70370bcce417301720c93f82670616d0d8c2f202e3130,0x6760c780c74e8786383618291e18d818d0d9890c644f86086f997ea125418c01819d57c3171831620c5e862a0]) (by decide+kernel)
def s11d6_9:=s11s 40 [0x805fca61c63fd8c14dbbaa4c08714cfbef77f30298e930a6bc55d0012470911408a40e4fc05063c00799fb0938bf2cc04a2412ac784ae33e20a81c6833a815e82669597efddefc9326dd81fc04077]
set_option maxHeartbeats 0 in
theorem s11l6_9:s11L6 s11d6_9:=s11g6 (s11h 373 331 [0xfe3b9db081cb70fe866e066c0652066a066806660664062805ba05fa05f4048005ee0662066075dc24002e8032f1a15286e19701968196018a017401840ee1ecd6fa1958195012e012001838194883c32810632064e1bc26c3a193019281920191819101908190018f99c3180315126c30602fc02f9023f02f61a11780f4029f,0xcb40c780ba40c440d2c0d28e869236bfd0658063a069007862067e86560636061e068e761e1a31c1a2818989e1a201a181a1083131b0b980f0c380bfc0bec09040be00ac408c06c241032a031a034117430d3830c183fa3a60d000cfc97e19f01858833d3bd0f57fff867606740672061425c833812e8612257e0f4d0ca46c2,0x268c359035802d8034f02d73835717616c01ab01708b983dbe86320652039e06aa6bd95d835416ba76c35303121347a6ebc3523b1d3469ed86a26bc350034f031206dbbe70cd40c980c044834e3a975065c0650703d203d23361940dd0f0cd00c940c000d180cf860ccc0c905da67fe1a681a601a28d7fc3320323031603171b,0xe1b501ad81948352fd1b85bc20eaee95f0d90cedbb86b405ce0c378035302e53b4ef0ddc41bb01ba8da68d3c3621761a8830dd041b081ac1af0dcc0dc841b88837003e1b781b701b309c36d036c036b036a03690364074d8f86d006ce06cc20d944c1b2016f030d8c0d880d840d400d8046f86be06bc06ba06b806b606b405ae,0xd3dbc]) (by decide+kernel)
def s11d6_10:=s11s 40 [0x3dfb628d7850a622fcb30128904ab1e12b8cf882a071a0cea057afdfbbdf9264c6d01b794c3831bb0a72242da81554605f91b8c63fd77fc0315e9660251209563c25719f10540e3419d40af4ac8c9180a7f]
set_option maxHeartbeats 0 in
theorem s11l6_10:s11L6 s11d6_10:=s11g6 (s11h 286 860 [0x7122edbf06e60ebc388065a437e037b038713c3720a4d4c371075e1c309fd86ee070a20de0972db06e006d006c62bacde61f2e53fb0dd0e6294ba5186de64d769e34c1c20a5f86ce260d941a787060704257c38103660380037f1dc33d306fc278c37d037c1bce1b6830653c61bb06e1b6030e469e1bd81bd01bc81ba9d0dac1,0x11438a03a503a41a5d287460744074207404c959fba4873e073c208a902871e726a5cabb2c26a1cc893790e24ece41aaecbc90a871c071a073a5b9390e600e300e700e6c41cd01cc899ff8730139e0e5c6d769affc990e5820d5bee7e20d43950394398b50e4c0e480e440e400e3c60e380e340e30666d768b2dbfb871607140,0x4b976c4ab076c076a270ed041d98cdf43b23983b113876036ba1d781d701d083ae8726075a70740075825cbfc392039f33fbf439138378125aa1ce0c83d2e0e2c0e786ceb91f50e4059f83ab074c1cd8b83aa33875220ea00e9c5d6fcb83a6039a039723ccc94]) (by decide+kernel)
def s11d6_11:=s11s 40 [0x304805f9494d785ca7c2fd032492345d68d93f2ccda06ac2559b0af6aeb3193183202f670b33fc103fcbf40b79209567de120af6beb232460472027e39a5e9660251209563c25719fac8c9182404fdface126c7ef]
set_option maxHeartbeats 0 in
theorem s11l6_11:s11L6 s11d6_11:=s11g6 (s11h 261 951 [0xc1467caddd2be2afaaca97d199a8a31e2af8bcea5e998ccecfb789459738a5349ccd77d1fcffddc855eceb34ef7ff8bb549a7531613c15e052f5c8bcdcfb78550a1649aa6f02dcedde151d30ad30b3bb0e7a65b62c2997162a9271eed28ad63aede7932128585a6313513cf3d3e64c333e98e99856cbb263a615a4cd754de14d,0xe4293e8a736d5a00559e67cf3649e4de48af25452db14deece287bc872f2b7ecd9cfa2b4215237e96d8c993f1534dfaed35f45619a4d34faaa42afac6713d98f4df25148a6f3a9a7c9455f5ae26f72dbbdea95f4]) (by decide+kernel)
def s11d6_12:=s11s 40 [0x3013b40dea0dd97e1a2c0cf6bcb30133ea98816f2412ac784ae33ee838d4482bdafac8c918240289fba0ad60699467fe23a2481b12fcad4a31febbf84d9467a59812acdd663263064094c2eb2ecb28904ab3f59194a7f]
set_option maxHeartbeats 0 in
theorem s11l6_12:s11L6 s11d6_12:=s11g6 (s11h 277 1005 [0x103c4e9dd47881c081a25c95fe5cfc2ea20602058205020482040c203820302028cdcbb4ad5261010100c64346fd08044bf41ff01fe8346fd08024bf7e954bf1000c321fd01ff81ff0a5fcbf0ff40fec3ad43fc03fb25fbf6a1fc85e83fa03f90dfbf8bc337e1fc12fc3f71866fd761f90fd2a4ecde70fd85c83f10dc4a6931,0x282120e253892a144103842304221083830842081208400824160a207820f89841e041d108103210704c2038de71038b710180cf4c20d820a86e5dad795c9dc41a1330832083008287474c2088206820b895d3ace652b69082c47880a2105410506c413176fcabf2adc973e202090824332e57c40313f0822769dd7769165104,0x97b97ece21803aef085e264ba2171cc95f4dc216895f1080e4840c042c39f10ac4c215021482058c21402138212820d820b82130c8b2883a26e4840a17621]) (by decide+kernel)
def s11d6_13:=s11s 40 [0x68bf40b72d542074fa43a3a7a099a4247bf2cc04cfa262024dbbc2412ac784ae33e20a81c6833a815ebfac8fddbfd82ef00b558f20103b3e90e8e963f928158fb77092402648c04f5051a859a7f246de9e89db27f]
set_option maxHeartbeats 0 in
theorem s11l6_13:s11L6 s11d6_13:=s11g6 (s11h 348 1070 [0x72bc6a9f4a95b1114378cd44440443108620884708820880087e470b1c2b621f0218821e821e1dc68a21d821d0cbb10e44ca6af708705a954173f3a4b1ba886e3deace2940a21b021a821a0a8aa2aa95c4330df96ba7ebdcadbb9b88643a4af72b6bf8dc4311d256f3bdeac6faf45d26e6637d7f2e4c6fdc9326d76218023a37,0x1d8c93a4c8a2a4f4ee2f38eb1b2dbcad888e087a6710c8ee3654ecb388a4708ba299117097e21d0dc22d8c21c99c45a1b57c45916a5d9222c0d88ae067a6e8f8dd6df511581154499b56814a55e1150114c11481144111410f81140113c113867366444d1ec54a1444c13554fe76c44b044a3a2210224894a8890088e362230f,0xd2308bc24ec86aa4f4ecaf08cc468b6eaa4e2348b388d076711a06119c6eecfc82af7cd6fdf8f4daf11985d9db7bd7b4efefa112c378bd44431b5d8894087837d886c460a230822f822e022c021a918a88a408ca08c867e118c10d0b12231119288c232757ce89a9bc6aa8460132e6d7ae6ce22406f1aa888836bb117c117842,0x19f8468108de2611a02f45e73488dc08da708d8464b6e288d624e2338c8629bc66baf11804b846a108]) (by decide+kernel)
def s11d6_14:=s11s 40 [0xf7c12224548d1101fd83db8c122fdc60fad041fd80f7b1e300eb67c75d0654bf2cc04499f56d5fbc2412ac7bef7e4ae33e20a81c6833a815e9597efddbfd936e90fb604821f3d2c808befde0227f]
set_option maxHeartbeats 0 in
theorem s11l6_14:s11L6 s11d6_14:=s11g6 (s11h 368 1136 [0x976cccd591ec96ac72a6693158f51e8e9972fc58c51e8abe9aff8ad8854b90c86bd62173b71aad14a3d5c9eab5dce475212c82afaee6e2b8e157d51eae2658d957b590d7dc635515b1959f56baaae73515b23d69b27e65694de795d7a65dcf31d927495b5649ea255e83567a5c91767d31d4f6b92aaf96a828c38a2b64ecde71,0x615e556ff2aad7fb7d796ba77756fd9097a2d9a89e9b13eeba54d6bd4ba924c7cbd562d58a9becd6a7e6ccaa95f353293c826d4aedffc4cab02dccbcb5ff4336e4d458a952ce19f766d57d1e4737e4734caeacc2a2f33af532d2ba74526e54a99ea967dcdeaa457d3f36e7dd94519855676774ad76a4e4cb0ac72a19685576b3,0x137519285457dd9f4d59579d484a294b3192cf4a9374dcba6627d48c8f474cb61e98f4473d30e4d89951c9ad6b8f33ca959333db7f712b1508552d59e5e4996ba76d767f5b7f71a054a48ad653a994a7aaa08a952a8caea29bc56b016c6ffdacd7495afec6f1425c56b5b796a557d17]) (by decide+kernel)
def s11d6_15:=s11s 40 [0x122d122505551723e4fcb30133e89880936eadabf78482558f7defc95c67c415038d067502bd7efddbfeb326ddd0b9b09bd933e57a449225200068a067a6e7afc7bd1ef875a0eba1a2a1dba0caa0549fd8165f]
set_option maxHeartbeats 0 in
theorem s11l6_15:s11L6 s11d6_15:=s11g6 (s11h 344 621 [0x3a02fd2e136129c139c1398138413784e24706e2661ee6f12e84857ff44e5109b6091a0910757f8996098a09720970095c3778b89ca09c0709180994096e09c87449904e304e204e104e01096c3744df04de1309b4092809ba09b8096a09b6309b409160992096822ebfd264ae9c4d104ce04870dc4c83dcde259826c826c03d,0xa080a060a040a02051e0a00071409fe09e609e208a009fc09fa09f809f609f41b89f209f0379c44904f704f604f51748528071e7088c76220021f8843304853b6ced913d010c413cc1228ef8dc4f204f1048916713c013bc421c0983d902de384ee17621c817082340993327e6c3291dfdf8f45d26e13b413b013ac13a813a41,0x89080c51d051c044004f40dd84f70484338a3608647621f828d028c828c028b828b028a821881cf0195015904644f004ee16c89063210c4ec4f21b49e4d285480a280a260e8dc4f6048305120ddb5d8a221b89180a02261164144052fc4ef10a1e0a1c308701b8a1a0a180a16257c45d050a050905081dc33d30a0e0a0c0a0a0,0x143010d014b842968c295829609c52b052a0dc50805291dc2dd174865e36bddc5281345270dc526052509d5692ba7a629206e9aee27e02438d89e41b895409f6090c09e80862095870a3e0a340a200a1409180a460a4408d00a3c0a320a020a4207b60a40708642d78a3e0a3c07fc07b4073e06561ba57ee]) (by decide+kernel)
def s11d6_16:=s11s 40 [0xc09f9660224c78482558f095c67c415038d067502beb27ee8465848b599f7deefffab31d074d66bd78cbf78bd92c158f9e868a067a054afcb23df04bf7ee89152345fbf740bf7be2e6bf26f4fee8a15e9325e57f]
set_option maxHeartbeats 0 in
theorem s11l6_16:s11L6 s11d6_16:=s11g6 (s11h 379 1294 [0x841b8a520a82067a615004c6d2c193714fc365474c6ca8a701e6aa12aeea29f131a8a7a0a6c0a680a780a760a740a720a70267d229b829b08d855a55dd59656ad514c8614b03722548456d278a500a481ba63614535053416a577952bf1b6a298829689fa42a8cdd8dcdb5144c614cc2094da514c814c0614c414c0614bc3716,0x55927c51550cff30ff85580557055605551805155042a982a90930aa20aa026153c1538361474c2a2029d0b6abc2a6e95d3f48756cd856f22a686e2a1829c86eb72bc4b2dad60a993aff2215ac8a980a963693d3f99d4dc75d15281524369453805481db5151c1518aad4545053705350533052e0825298a880a860a800a700a,0x5833c4dbc0d50ac00ab874557056b056a10ad2215a0159c99959333fa4b856cd75158c1598e439456530b5cb570b5edd403c0564056305622a65cab3ff439532598973dcfb0451584158035d7f48ab40aac0abe0abc0aba22d3fe7b0c5c3173e4fb0551570a717fc8ab20aaa27d9b6bba716ffcccabc2e7e9b78328ab67455a0,0x28ad60abe757b515bcf733549c8adc3780a8ad42ed7fcf0abe2e10bee9d0abc72eaf7dd39cbce7c214569055d3abeaf729c257b6515a015904b44cfcac1af1896f3e12a2b3966aeb99e557e559f856d10850cf4ca5f8ac67c9ce2b60dc92aa5aa57dffa61588b74dde4cd54527ecb6bdf0a5c295e79dbc094561177f6455b05,0x15ccf715c815c46154570094b78]) (by decide+kernel)
def s11d6_17:=s11s 40 [0x4257efdc6d4927ee8674904a9f0093ed02bd5e55608a41efcb30133e898d16f2412ac784ae33ed8675415e20ad7955a1148fe482ec2bcf9d964049f448d17e232848b593ed3effd597ed3ef0e9ac8dfdfdbcac8dff0567d]
set_option maxHeartbeats 0 in
theorem s11l6_17:s11L6 s11d6_17:=s11g6 (s11h 341 1396 [0xbb89ecf92764695bce89ae7e1488ab6eaa0af03329a65d33e9f36ecbeeae93a4d66babdf85406b24aa66f1b55dcfae1ca01e1bb282ba0ae4a55249c4f67c2b8e6c94a8a8056475e5ba282b830ae19b4ee7cc3c3c3d5ae9ddd366f05c4018ce882b65caabb13edc56df705056c1eaee7519fb8a4cb5d3b2ea56fcfaf20fd0ab7e,0xca29971cd262f4cb98433d394b0caac95538e99bab8532d3dbaec2eb5428effb7972254993cc849196d565f8b30a39912a9daa61c814587a26d8acbf5a89940b73e5c977f589a6dfd456bb1d56986c057095857e514fee534eb892b37d749798538b6bbea52b5499827ba2fba7493575d5ee992bf9a04558e2eeab3fc669c74c,0x526665cc932a88aa96bdafe7feee29389a26547b935e4d4577d9c97543d53bdffe15aceb9f142afad2273cfba]) (by decide+kernel)
def s11d6_18:=s11s 40 [0xa32c15bb8cf881a28c924fc1082a7cf9412b809b0fcb30128904ab1b5c10563a411626f882b3e7ca84ae3f9209b1053e7a593e8838d5ea2e0ed43f2caf9244d7bc2412acfb61050e36bd45d0ed4927e33a593efb8849fbee36a027c7ea2a819d2caf9210977]
set_option maxHeartbeats 0 in
theorem s11l6_18:s11L6 s11d6_18:=s11g6 (s11h 328 1292 [0xa305ef0b707327e9aaa2592dbc58a2d982d902d709b5cf8b6e257c74c2db10e28b6a0b68314a2d982d90b22b14ae9ac38ab85b117ff5995a2d8098b516bce16b84c93a662d5d454d7497b9f59561d55ffc5ad385ac12be87b4f5f4b7d28b4c0b46261638e7d46516ac16a857c5a2059d058d05892fb5bed45a90b2516a0169c1,0xb9762e5890b7a30b9427eed3da775dda173416f04e9dd70ada779173016ec6172c172842545c90f054d8b8837252fc5c905c81d25171c5c2e303a3c579b5d64c2e282e21d6ebac2df0dc2e192fc5c010966bde45c205c1185c00f2559c5b81b85bf25f8b722616f816f4ef22de02dd82c582dd02dc890756161cd7ce2d9acadc,0x4ad0514546cd05ef79fd930a2837defd63895325d144ce4cb85d610bb00e9932664e99d154d54caf52ea90bae0bac274d5cb32ba4b2ca9ff95d69a5642ea87ffa58559d2b0b7c7241545d439f174c4c2e902e888328b72320ea2e817eaa1618df22e69c2cf82e782e6085861afd5166c42145ce10f596d73f7eadfaa]) (by decide+kernel)
def s11d6_19:=s11s 40 [0x1a122c7cfb848c9d1a4134e481da9f9660267da205bdefd012447d7b88109121a3880878d7ef103ec2157ef103ef62070a3a9a3a8a7e898a98d188025582d249089105c410307889882e29d12b82067df]
set_option maxHeartbeats 0 in
theorem s11l6_19:s11L6 s11d6_19:=s11g6 (s11h 354 1497 [0x426abe69356539aca6ba9b0aa7ab26ad7aa6cd45b355395369f1584566c5bfd57ed2fb4bda4d35c2ba9d469551d38ea97c2938aaa2a59916a751d6daa0f10d4288e96970a6cd7a456da455de7fcfeaac996ac32b0a84a27aa8acc755f32f26a6c988a62a994a9faafcaccfaf8ebfd2f8ea0b09dd8a4f97df9661af767ef985e1,0xd0cf4ddbd45e45bfe865c4c6aad9d2a148532759e6aeebbc256b67715d85ed1a9632c77ab5ab93b9acccb094edb5751ac76ab5cd79aa73d31cab5779928a593955297239d5995e69557f7280d4364eab98d4b5ff31d59851fb57b49936ffb18eacc2ad972b4adcefafe5c98dfb95b585271ab42abe5aec56bb15b70f66cae75b,0x14d668a6556956c210c890926ac9770a99249421917653148592ee0860512bb08608fe43a88ce65e49d4e3b52125e458e65e147399b7ccb48a4736499e856d55bb7915ffb678b682a3957926c2b198be6b23a867a4ecef]) (by decide+kernel)
def s11d6_20:=s11s 40 [0x3733efb7981123e7dc241b28d195afdfdee5fbfbcc9f9660244c6c162c10d2488f9f7091130a2470910b7a24fdfdbbff444c7f6efee1137612e9f9667d12a6bd01247091c3a346ca8246819abf1835e844925f]
set_option maxHeartbeats 0 in
theorem s11l6_20:s11L6 s11d6_20:=s11g6 (s11h 333 538 [0x63a063905ed05c710a8e08e8267fe31c010e02a3031b831b030e8c1708990a8a08e635ffb0c6a0c6835cad89a20c620c5e37631583198dc2a01c3190318030f08434384382ffb05bc062e0c620c60733bf5842805fd13462f1218b8e677eb0c5a762fe0316034d7a1576316031582fd89b109c1d37b18a818a4429f82679c131,0x9e0c9c3ff193419304325890c94217086e159842d38b84650649064806470646021d0b85ec27210c020bc80b840b260a4608ca30c6a0c70043a24c23403228322021c83218321030002f11c29482698864106401bc2f7031f8d152018f818f460d3418f018ec18c8187417fc1784170442c902a082910269023203a608706b54,0x68cb4067aeae196408801d74658022005c9054404720653064d0643063c0657192150c11c419584314032903260c321031d9dae195442a1026a1c10f810f899854a04783b193c1914618f818dc1950172042a4823b8864e06441863d06360653065210ca22432809d36a3c74d0a2408782dd460205e53b4c170810f09308d00c,0x331832f01110331032f0bab866106600221065f065e065d0221033d3731bf591baed26e77eb0cb825d19601d726d351b8cb62637]) (by decide+kernel)
def s11d6_21:=s11s 40 [0x122305fbf7188297efdc010898e4194a1b1a6eaa6e9a199a143a092a0cf9247092f0a34a3abf7f628ebf7f6216491c24bb68d2eca132a0d7afc1124709077a38091b120d963632b37c112dc7db]
set_option maxHeartbeats 0 in
theorem s11l6_21:s11L6 s11d6_21:=s11g6 (s11h 315 1630 [0xab6ab68b0e2c3caa5d59e54224066d02243b99c098d569f5acd6d85c5d76b5e897a45f797e05078c881466c1866b3bd92b5ab6ca6e33503318334833408dc6630597450abfd866608c53294f055a95b558897a25f79422301e3022301641763328333033283308a2855fedc3ca3330ba33390fa8ccc0cd1bae1994088819901,0x8828cf074bf5da4afa19dc5cd786761257c674074c872aeca9aa5fa52fd351bf1d2be87aaeea33a81138c33a0113896bd92ee0898cebb08985c5eb3844a76b38ce6044a0f38ce676a2955ffd0fac40a02b802b913592e25fc8ce40ce20ce00cde2bc8355b55b454337119acceb462d3cb592daeb8aaed4bd916a4e296aa6529e,0x848c0d0a376e9ba34703468ee12303409ee3460db768f1a2ce8d0425ee3450d8d04478d3c6892e556d21a205d43439c86861986822dc685067f1a3421d4aec1ede8d06670bc341033f8340831a006c67f2dfb9fa4317867e067d1bb64b90d5ee5df69867c19867c193b2e8add8cf60cf470cf276dc882ae6bcbaa97a8c954bf4,0x1ee3480347972a]) (by decide+kernel)
def s11d6_22:=s11s 40 [0x40c28c18c00c0dd604eb2304cb04b4827a310520024191c8bea17dc7e515e310520022f31c9fbd7049f449bb28511b2fc623f7008291e1fc4fc827a91a9fdd747b35fbd7049f448810a1089b67f]
set_option maxHeartbeats 0 in
theorem s11l6_22:s11L6 s11d6_22:=s11g6 (s11h 250 1681 [0x7973e39d61ca2b869eb5d8a61e87f7ffc4a6231eef9569854cee7db349a671349e98af74d6beb96bfccb38f0b0a661e164d6a9dbb0eba97755d875c5ddb68c4fa9ba2efc7316d215d1eb787b5ac3f018c5ac75db34d3e27d53212972d7d265dbcf67332d2bb674153d7ff64f664e4b4a5cbb649a7d56ec4e8565a56b28d54acb,0x14712be0a31d4720a281ff6adc06312482882ece69653ca4fb5129a566b4b23d8a5b5260cf4c5e984bd3239ccd33ebffe22ac993209b24fb7d565ef4c8]) (by decide+kernel)
def s11d6_23:=s11s 40 [0x133e518d8637614e82dabf6d80265bd48311f8267dfec636f48533efbddfcc3130a5bc26455d058a291f803ccfd849c9f8267c62f600536ed8204cafa01e23f04cf946366edfcdfec00e6dc2950854bf18bb84c8a6eca04723f046e90099447fd]
set_option maxHeartbeats 0 in
theorem s11l6_23:s11L6 s11d6_23:=s11g6 (s11h 181 1728 [0xb1f51f4b2c92455f93919b7bf8f94d2bf25d5b1375ff0bdc4d26b3ead56ccc95d8a6229584dee61355d57fae99d29fe9f3d52a7ff6512f28258ccf9073c1e8b4c171026c3aaa6548a6a6da60b89d37bcfa6cef0a3ee28fc2ab5dbe6645269fb7d716785bd8ab765e58b4972a9fdc1453e31edb97b47292405701490a60a4086b,0x11ceacf432a39b2d8aba0ae42a01e0c2bb42c64afb8a6c1d5015a06dd03727376fd9ab89a32135dff97b605199592d216c8735da4d2cacb55fa5c2da67cffe]) (by decide+kernel)
def s11d6_24:=s11s 40 [0x1a122208436148355fc85dbfd849f8267ce376199a8837a1ba82e2bf09d47ef1828d06c2bf90bb7fb08823a2380994697e4bf4089af0854d81328d2fd8fe80a35ff11d2fdb04d84cb7a13e5fb628d7850a620994175b67f]
set_option maxHeartbeats 0 in
theorem s11l6_24:s11L6 s11d6_24:=s11g6 (s11h 225 999 [0xecb9326d26bb8dd80c6eb03ff7c6ea132437489b51ededa3c6e806e71ab9a83a924a373086c119ff936acf8d80219207fec99f42952bf42546e5135ff34552e7e372086132ffb347d86e43b434a9c3719da8f8dc40b5a0d560d2873e36f83668354908a8dc22e7d372e7c67cfaa1b801a48e1a4c4ba651b301a9c11aa01a4461,0x126ed52618e02363800d4986d8dfe5ba1f30dfc7724c37e899bd9d21bf8651ede1f0dd00dfa0df470de20dda0dd827e37e037a837d8d1ba81be81bc0e217bf87f1f8dde0df27beee9b1a61be01ba41bdc6b521ba0e18dec0dea21bd01bbc4f8de60de40dce353631bc41bc01bbc1bb84c32f4d4c31bb4ef]) (by decide+kernel)
def s11d6_25:=s11s 40 [0x7ee197efdc42ff50fb18c158f23080b3e91e87829f9660267e530e466ede467e842fdfd5ff4330436fa8837acfa8cf681ba858e82e283ca813a7f7ef19727e590127d12344288717e311fb800a37f]
set_option maxHeartbeats 0 in
theorem s11l6_25:s11L6 s11d6_25:=s11g6 (s11h 286 1794 [0xa01405b25cf420703f597f3927e62cf41cf38569603303fd6b2920301d3723dad7f32d202d9dd4db58bfb6dfbafe5fcbcbc91cf432fd97ce9985926e5f44697d5abe9806916b65e76dabe8d6b35d5b44632d2bb8afab5f2757435afe609dcdbe7c80cd026b385b188f853631298a608c86a5c2342da5a7d61178d4862d9298f1,0x72ba1d76d1497f61776f666985bfc4faee28792616922db7498f4599dd6e2405a025907a2858cbba59bc05b005a3b13eea79c7ddcca483ca259202e9c0f29dccd64f944cd95d80da080d60cd00d41f9601a429f6525b188ca68a4f2b9a12339b5cdbd57c4e773972b5f683f018c148b9392926e4e49e9]) (by decide+kernel)
def s11d6_26:=s11s 40 [0x1a5dbfd7c4101a2819e9bb6bf30547be202891e8a4a8a4687828152bf2c8f7c12224548d110209ea09da144948711b20c3a0c5fbf7148017efdc7268488bf7fa11181fe3067d]
set_option maxHeartbeats 0 in
theorem s11l6_26:s11L6 s11d6_26:=s11g6 (s11h 361 1876 [0x969d9bc62ad2edb940e18299733ec9790f7c055dd4db4cce749b29fccad188ccccb595dc52d49e316c57fea8259c8ad37b9a4783dadacc05b3a6f1ace6b442564a7da44aa4316dab0bac2d2a6505ac0e9ba2ccba88592330a12e2b5ae44d4ebe6aa378afb16405a17c884d82e92529bd1e883a2139016c09b05ae1cc7fd8ad7d,0x1a90ebd01706d07a39552d25acbf98335e61ccb99f35e5bbc5c4e7cd6452e72427a2b4ca5996b914fac8f5848b0af945c05c12e8a574f33c9a6d219bd7cb99580b875727f729f8afada0f2927a6ca55736faaff912d65ecc49912937465d33596a2c9372fa2930d8ea2c219e9b97db115261b115172f4366cfd2e99b6c51e8e9,0x31642848f5261547b46b6ed12ea9dda848d56ddd1749b96b59762e02e83e89cda69d674866f6730a5201740170e84da264]) (by decide+kernel)
def s11d6_27:=s11s 40 [0x7be091122a4688810a21c5fbf718bf7ee01342445fbfd0cbfd4bd131420d5c9f69f7e45cbf69f785aafcd2edfebe4fc133e71bb0ccd441bd0dd41715fbf709d5c9f898a7df7e45f85a906f]
set_option maxHeartbeats 0 in
theorem s11l6_27:s11L6 s11d6_27:=s11g6 (s11h 366 1809 [0xe3df06e3de83de038c03dd83dc83db023d98874207ab07a8392be3dd03d783d383dc83da832ca8f68763d903d685fc7aa2bf8aec7b11478e580f700d30f521c94af9b91eb84123db83d30d18f6c0f6a3bb79c7b007ac12cf63da0999b149a3d983d783d903d88a3e34b87ae07b0041d31a3d783b0f5c24d4c31eb41d0f580a4d,0xee3ed0c9f8fb20fb00f9e0f9c2646e731ef86a4fd87d712bf24e3e383e30ba8dda3eb087d507d41938fa604de251f074c68fa40fa20fa00f9e0d7243e28931f041ef468f9c268f8a30f800f9a21f301f2c68f9421f241f20e1f1c1ae1f14598f783587c6387c51a31f101f0c1f081f041f001c6469a43dd8d18f7e28fd3cdae,0xdc81fc868c7f107eb07e01bce3ea83e603b7031fc01fac1fbc1fb85d023c0a9468fda0c7ec07eb25b5771f7c0fe8fa80f960114067a618fd40fd20fd00e987e707e607e507e407e307e207e107e007df1dc7d907d707d107c9005a06603903e186f6ff2da8fbc3ba43e98ba3ee83ee03ed91f8fb01b8fa00f9074a71e3e103ab,0x3fe03fb031fc41fb01f941f8c1f7809c01f741f5843e9087ca1805c0263c983ff03fe805303e2015383df831f901d72e8ff80fb80ff60c7fa1dc7f9033d30fc4261e1418ff00fee3b8fc20e987f607db130f120fea0d3014a0fe821fcc61fac0a981]) (by decide+kernel)
def s11d6_28:=s11s 40 [0x891a2144948711b2fdfb8a5f8e5ba93a6efa11ea004d09117e191fb884c05f9660267e530e04eb76a4e9bba9fbfabfe866085dc276b37b80bfd441bd0dd42c74171209d1e54068a067a0549fd7165f]
set_option maxHeartbeats 0 in
theorem s11l6_28:s11L6 s11d6_28:=s11g6 (s11h 221 1937 [0x408040680f68408840800368880f08021806b1760350034840704068c03303fc80c080b3bb7eb25fc7b5080a0809080803f1ed4eb202d1d26dd2eb780601bd0798e936e1ff41d5006003fe900e100c379c8052dcbd3379c80439c9006700d6262008d9219e998801172690000fce27eee3ff83a661f98374e87cd39751ba7e23,0x6f390ab9f88200845e659f881f074ccb3f103c103a220706e65c40d84629034347a60640c8de72060205c23d5a97152bcd9d7736dee71d35be936e3a6ce881608040815172bae80c0326ab7ef720506abc790265bf7937b902447f35bae2024083843e9010041a21ed8e0170203807d0440316e]) (by decide+kernel)
def s11d6_29:=s11s 40 [0xc41bd0dd2c74bd4853e9228836bf0c15d8df904f45c4b27c9ec28f8fd0236578c414801070fe2e2599f27b451f4fd02de2e21881f3d049f38af18801032081e54349063e1f8267ce356199a8837a2e23ca979a4a18fafdfe87c904fcb20209d5f]
set_option maxHeartbeats 0 in
theorem s11l6_29:s11L6 s11d6_29:=s11g6 (s11h 328 1397 [0x831133106c3593a4cba41a9c2cc895c834083313a6d75a2cb1bfc83208311105e3104a0c82e0bd1060220a8441089a4178417038f841484130411841384168416034882b1105024d190541052104672720a06b6ba95c64138c4130daeb48250641204118411088211262f4d6ed3220801b275765df7e6206464e9320f2048e1,0xd5f21302124211420f84c42584248cb9ab9883d137b884a0849084817268d2211c44230d2114e21104c421895f21084d210457d31080107e107c107a0e40107826b2e190060e4430d00da310762e01ac6a601a861c844d01a4e65cd1c804997106624c3a20e8441b093107230e3e107026620c8e16581d88371a2cc9bfd8835,0x872708543b2148213c213821342140486429888511a415842a834885412214c499363930937b57214821342144d74db7acb88501884f1b5d68d221381d100824d1a442685e872413484c137c42509d]) (by decide+kernel)
def s11d6_30:=s11s 40 [0x199edbd76d46015f99e904f4127d524a578c4148010706ea1a3814b1fc457864105f868b033daf2cc04cfaa6205bc3765356e903d9bc21bacf9a3a0a5a7e236dde86446bc328377537a136413f2c9f28af18800b1d124420dbf]
set_option maxHeartbeats 0 in
theorem s11l6_30:s11L6 s11d6_30:=s11g6 (s11h 299 2134 [0x12119af874d585701ff29bcc5330b526659d842b91970b24c261ab7627fd96af8e876e6a61f2beb49a659a6a66b24369ac32935bc8b4c1e70515aa9d2f03ce2ed30e986cd3e4ed7b4d5dda42d34d5d7e53b55da64c2d4cb5afb4d552be20eb89936d34cb84690d7bd1cda5245bce07c8234c9583fa299730f266f7972f936bad,0x3170994fb398cd5c4a7cd9dadf5970a16eb79210cf5d97a65d13429875134c9a993229b52d409616f3b4edcbd3278d97268aee0f649b866d3eaa0a90f858e54855cd933276668eb827a]) (by decide+kernel)
def s11d6_31:=s11s 40 [0x46f5f5c133e31801b7d0c8819bd0c7414d4fe40663fb6ff7841bb08193f7822633e1ca81269fbeb8804cfbc10fb485f9a6ec630036e1882fa23023f04cea262061463660c60a60060ed4c13343bf433e86207fd]
set_option maxHeartbeats 0 in
theorem s11l6_31:s11L6 s11d6_31:=s11g6 (s11h 267 1785 [0x71ea86846c0e9a20198b76f590ffb76f644b844b03d50a3fe1d200964f72254225056fdd80d000ce110e0fba0e8c11060fb82ec893089208910890088f07db088e088d12be44604458033044281ff488b0745176445088891dfb444403fedc8843df1d1077221c22180ffdfec885088408831110407fefaec85d082d08070517,0x9d09646f644b80ed08271074b381da3b444d844c844b844a8138812d9c40a03a81c3228001b06966a3b113e264d22786ec89a08980068089601d908940270025a06ff01d93b22741eac019c225861153f5ffc409013803a5037f9ee44e8436841b812383a496e0ec0ba44e1ee44d844d0123812303a70d07600ffa322642260b,0x45605fc06208ab073c080a0730020723e59983bc114a1144112c207781f782284e225859322901f781d444fe4a5eb76f7baadda16b1d91541152109c00d8057205922ed3115000d8326914e0ec45309934e8562294776ef22290e01881cf064d91465bf41db2bf83b676dc8a23aefc450]) (by decide+kernel)
def s11d6_32:=s11s 40 [0x1fd42a5bd2ccebeabfabee826226f5fd5537afead1881827ac13b6146f5fe6537aff2718d9bd7f518c14debfa8060e6219b10c5818ec1e760acb0535bd7f990198dfaff2f1442b302067d]
set_option maxHeartbeats 0 in
theorem s11l6_32:s11L6 s11d6_32:=s11g6 (s11h 432 94 [0xa2764680467810401f82b4119c119a748cc08cb08ca08c908c808c708c611182748c03bf90160e62118a118804100e7811860ff230823042300082005d405c422fc22f80820081c22f4ec8bc08bb01dc00621bf917411721170116e116c116a116811661164347e931cc0ed22e4588458045784571d22b4081c05c41bc012ec1,0xc2eb1176ec8fa08f90b91f011ee11ec11ea11e811e67647904788458888b008f03b22a423bc23b823b423b022bc23ac23a823a423a022b8239c239823942390238c238823842380237c237823742370236c6236823642358772300018820301cc8ec8be08ab08d808d708d608d508d408d33b1fe45f0460003191f915a11a411,0x245824542450208c244c0eec24482444235c2308b71f8022cc43fc8fc3b06082440243c2438243423f023401f800e540fc17d090c07580379090b3b242824241fe44411f9210120e120c22414241023f00198240c240823582304062824042400e8fbe11647647f847f047e847e044480c383ef86f23ec0198233c0fc75723fe,0xe118c12600fc21168764978497044883f082608496848d0496049584738495026008baed1252125010fc124e172498249410602490ec9230922092108f40861080e073601f4073e09201768912090501f403f5091f3b2478247421342470246c2468246423a8246020b820341cd407b41cf424582444241007b406440f28245c,0x1425102f447104648bb250c1f9022dc24ec44969d921a121811fa11f61284128211c2041a11a2119010100fca0fc60f720eb20e5a0df41280127e041a0fc60988116c0e7e37649f049e83f2047c049e05c93b04c3093a3b24e424e0249423d42380231c21881f8822d4449b9d926c126a0fc4098411da126812661264126211b,0x11ca11980fce117400d022540ec94f187e70b80ce7649a84970490848d8487047f0472010704690465840483f303ad03970820e07e60de45c83a0003400339d924c122e129c129a1298129611ec223acec94a08e308d808bf08ca08c306fa0863082f094909480947094608bf07e507b908b808ac06fa1225]) (by decide+kernel)
def s11d6_33:=s11s 40 [0xa7416d4feb286226afa40872c623f04cf9c60c14ddd24fbef30bf4c9780a0c7800f33f612717e598099f94c38c18dd8462820be8021ed4fc133e71800737614a9fe828d7f84f845a048afdfd84fa7f10a32f0d1606786207fd]
set_option maxHeartbeats 0 in
theorem s11l6_33:s11L6 s11d6_33:=s11g6 (s11h 258 2385 [0x3eb8641b8172596d47102b5996f55f01a818816cccaab6f865725e58ff19ad8b2a2f6abf8ffb75b56555f716b3636f627b6643f4de82985e9536aa7a553f5cd9bd41a21e6518c7b6f4af530d26a64c2532b541e00e653cd52daaf52f03c02dcb2b2aed806c1bc128b7656a9ccbcb72b6d16e7d3f595541df01df05a99175a597,0x43953b6429bea1ca01fd49eebfb3414a3aace749b0e5468f6bca94af4a84d269bb5e4fd2be536f14d857a94e7d53eec4a666deb549a233b126c2a8f8d2e15255ea50b60688ec8faa4d4c342ab48e94857a552694ebcfb8fbb138241e912e4af52f03d27673b32935bd65655d80da438a0e703340350902b23eaa1f5c33ee311c,0x80da25555215648157603500e481307a8251]) (by decide+kernel)
def s11d6_34:=s11s 40 [0x1b10384823880c2d1c4046ba837a83769f868b033daf2cc04cfaa62028d7ba0ad60699467fe23a4fe51666c2e53e17e81929f9656ce206ac89d3b38599fe081fe9f9c40d7913a7e099f38d9ab0a14c45f9660267e530e10187fb]
set_option maxHeartbeats 0 in
theorem s11l6_34:s11L6 s11d6_34:=s11g6 (s11h 281 493 [0xf6183e22be4b484b4048d089671a0f8089671b9f448c09a408837e053183e273e9881d077e10d805441d8aa481c1ac1ab0efa268efe703e02996b3257d14da4fa922e2209461a2598448b088210bd3464b3048a89c8461a882319bea571904e12285baeb490e061071d24341fc4e08348d2489043d00fa16e4888c6580525941,0x46ae8e986112ff9254111a726a60d595c9291b4321f8f7eb2e220044940dd6f3257d33276a57c7caf92d8124c2625ac24944d692d4124803ea21fd41e10e07d46eec6dda248c61e0c4d5dda4432849109ab881f0782092107435d8d2247c4887c1264d8f0224ded5d22478213421ecd74db7addc8850091d2dd75a4b4848d8b9,0x10b8ce7b625c064c9b7fd864b7888e7088e18749c74cba1550d4cc2297a6e25b825b]) (by decide+kernel)
def s11d6_35:=s11s 40 [0x2cc04898e82c5821a899f75d1131fdbbfb86eccbd131feb7f84b90447deb4842891c2045d2891f9667d12a6bc334823b7868ecd7e112868599fe4bf1c120bd69254826f187e598099f68a4089af78802158eb620207fb]
set_option maxHeartbeats 0 in
theorem s11l6_35:s11L6 s11d6_35:=s11g6 (s11h 303 535 [0x4d8ec21b3b24cc24bc086843fc03c41c10d04bd9d925c12f42190400f0e12f81264043212f62ec21907f707860219097a0978192ee24c008641f26f92692d2225d021284325b8644ba84b984968cc3fb1c4b784b68c4bc84bc0897718976064ba849604481c9b0b782f4d1d3335aa4ba04b98c49584479c4b904b89c18b82cd6,0x2130e33764c904c88d5ab1320131e2ed131c131a043a131821fe41e2c43a1810e8c4c58cc9affd9131413121310130e261930c0e93a6d05123498506d629308130612fe12ec17a664b930c8c3ff6a95043a31304130212ec35126a2766c78a064bf04c00c4bf84bc9d926e0d223b42f5c93aea4d25f824d0086c4897d399bd62,0x11334764c8032610624ec1ff01c3825f02670266444c784c304c18dd9274043e21fec1e38e087cec99b099411314130a1304372264cec989064c08c32670449c844989970f1a241708d44cd836a9499209881899a0999098009770938089209980997130ff40f18132c132a069a0438043a0d8204386a92650264c25dc6932]) (by decide+kernel)
def s11d6_36:=s11s 40 [0x37ad2b21446cbf7f631051fdfd8998e4194a1b1a143a6f4a092a0cfafc51d1fd885904de70d41ba0d7afcb2482f779434c0e5fbedee67df6f31063c203a6c6c412099fdc8fef31041d30d104907f]
set_option maxHeartbeats 0 in
theorem s11l6_36:s11L6 s11d6_36:=s11g6 (s11h 279 2371 [0xcec977129e044a21929c3cd7133c04441354134e1352134e129a0444133e13501340134e2e929844d713440442134e12960442134c21934c0c4c9a509a419727e02e0c4ce84d184d1024ce84d084d0093f01706c99d17499f05e64cf024ce886f34ccd97a6867a179f5704400e842203a8694b94c93a4c3aea4d1d3337af343d,0xec9b419226c84622fb8e7aece9a4d90d988b6fd26cc1a7b49b21dd764d88bb3ae4eed98ab1e34d6ddcc558f5d97a64d26c06ec9af1977264c4aa093b2699464d71dd935a312a626b4abcd3aa192a4265c9350a3a6a57c95114856a542270227132652fd2659c9ac126a57d135634abc4a8011289761128a52b6aa1128bb3f24d,0x49b3b61fdba44da8ba4d98972]) (by decide+kernel)
def s11d6_37:=s11s 40 [0xc414801071e1a0488fca0d02bdde46f88fca2bc620a4004506393f7ae093e890a2365f8c5b8a5fbf700818e9211e2fc4064f4127d1220428bf7f6317e3977bde8008f53f049f448817ec065f133ded7f]
set_option maxHeartbeats 0 in
theorem s11l6_37:s11L6 s11d6_37:=s11g6 (s11h 308 2484 [0xdbd27084ba4e38db7f2708775afa627186efe9138a347e9be9388759bfb00c437bb270c4a3f01c8e2708ed2e64f0fee19382359851d89c01326937e32e4afa65de6f474c9a97257d376c9137c5bb7be6e0f64ef26f45c96aa5aa9308d03761f604de0c4dd84dd093371372067631370136e732787b136c2ed725ca972a5c95f1,0xa27705c4ee9cf93b8325dc31d3592ee5ef4c89db1ab9f44ed1d9d13b22e1a793b02ec9d71313ac743fb4c4ea84ea04e904e98344e904e88b89d000681138c1388713862272c271c489c3100ce2033415e84b96bfdcb3a273c60ae4e27381d89cd132e27306019866ab766e97ae272c489ca147fde5744e49aeda04a3fd89c81d,0x74c19e98744ef83a644ef03a64dcfd13b6313b0268676717]) (by decide+kernel)
def s11d6_38:=s11s 40 [0x1f7bbf9862614d78ab8ffa852e3ef5a0d7148fc01e67ec24e4fc12be0052eef006a087deb8007ad1fa26ddfcc00e6dc2957f093d98ce872b024dbd04cebfaa26f5036a518d98918b98c0431d1a60a60011a8f8e081437d]
set_option maxHeartbeats 0 in
theorem s11l6_38:s11L6 s11d6_38:=s11g6 (s11h 291 2528 [0xa852293fcb4fa6da1948d06576996999df5ec64537bb5132329252cf2695af884d34b2ee305b99492f29e654f218c16e69e599fe5b3e9b2b2bb1ceb827172ccd2c8ccca4aed7132728e63cdc643547290ae8f69dc50cebc56b19acdde3b501c88fd78c74a724666bb14ee3da7715acda4b258ec2c2b642c3df2d685696b5afb,0x16d65a6557e9271cb29bfa63e8547ec4b579157e8a71fa9b7bf8f9cee695facdd713b9156c8a5aee4b66eb5d3b76e4b6aa59b539bbb44dd7665b177ef926f3af2bb5ca969326fc134b293af273ead2253b9be9952dfefc85fc2771e80b6756b329ad0a85b452c8af2d74eee9b46f19f50b69314de9bde6234039c5]) (by decide+kernel)
def s11d6_39:=s11s 40 [0x1e0898cf872a049a7efae20133e910d17e31801b7d0c8819bd0c7414d490421e23a238d48d0fea24042a6c5f870a7a80a35ee97ed826f5143ef5a6132fdb146bf16a4694a5b2029d7f80bd04cfa262060c6de96a147df]
set_option maxHeartbeats 0 in
theorem s11l6_39:s11L6 s11d6_39:=s11g6 (s11h 231 2596 [0x4b2ea76599fe6615b84a57ecd2a694827148026655a5c947e0676689e339d1478334a51f08a3d38fc947829b31f628e0ed47d0c9476599e7ca3a10c857274928e465cfa6e7ca381921f973ec51b090084146e5b948dfb25dc51b0ce2b146c73146a25d64a343aec94642ec96a2519925a8ce992d459a5e72d12325170bb28b01,0x997652a1252854414a6324a115052601330523994af652a052885258523019eb8a530a50147cfcac9a52283aeced9494148847b74a520a510a501dfb48a4f38a4e12e5d949c30ca4d0a4c0a4b1a525098a4919dfa11408a480a471dfa52305228522012c8caaed9687d8148632cb062ec9cf3ba59f4d946611945211b25a724f,0x5e8a52126455149a149025ddad7db]) (by decide+kernel)
def s11d6_40:=s11s 40 [0x91409f40c11fc4146bd221a2fc62a20056e102c98ce872b036d82c2c0936f42a5b52ccebeabfa82675137aa98fead18519298718d98918b98c0431d1a6f4636a29bd7f500c0c760acb242843c0c7fd]
set_option maxHeartbeats 0 in
theorem s11l6_40:s11L6 s11d6_40:=s11g6 (s11h 301 2645 [0xdf79e66ab253f292f96bb5d5aa6a48251ef84825597965daf859671e5ac84f2cecdb80e42e15d74ad6fb5e66a12c9db71f8845204507456b5ace6d32b2424e6807e23fab963cc49c9ec5755ae4dbedb9d51ca36e90954bcb6b7dae3f29978c8af9742280de76d8d06ab5f528ffb15b7867a2bbe5b6b8ffb2515a31ff649a8b7d,0xe7c544fe64e458ff8c261792b2351344e50eff68acbd0a4ea62dee2b58c26261ad686662cd6f715afab5ad9a3d2b65399ed236d73f7691b6a7e574f3a949b37df7d3e573a4e7935db56aa8a58d951d67e5f355b2a394fa7b59aebcb5de4cac979acd4d49d9412a656ee474f2604f24c9775929f914b826cbbac94fca99713c2c,0x973f5dae]) (by decide+kernel)
def s11d6_41:=s11s 40 [0x44c67c395036d0585024d3f0a96dcb33efaefee099f54c6821b7485fbfd801cdb852908215470420e2f74fdfbbdf8e18dbbdf8e14aec24d420a35e910d17e31803436fe0be203951c101c29fb688126d7bf708b3f8809177]
set_option maxHeartbeats 0 in
theorem s11l6_41:s11L6 s11d6_41:=s11g6 (s11h 240 2747 [0xb68ad96bb14c3dc2bf71b98a4cb5d3b6bb6feeb6edc5e7dee2d6da3c7a334bdd6dc78f869e21bd0d4c2cefd08a01f2d26433298e858424f28e51d3084d90456045a04783474cb5dcfa76b285941393327a5725cb5fe525e93a184cbfed5c9d76b9249b4d30a4c13436aa929df299f3b2b4859fd92bbdb2973f79da6a424c48ae,0x369a19492f36c625a531991b6b68a4e3da25e98663f7b9fbad7af6985da2f66464bc9895da3b27e7be9509a0188ebdf5e7a49c9a9ed98f4d71e2930de8eced8a7c7a656446]) (by decide+kernel)
def s11d6_42:=s11s 40 [0x306dd42ea02831e003ccfd849c3f8808163c11319f0e540db416140934fc2a5b77d72ccfbebbfb8267d131531a284206dde087da45fbc10fb345fbf9bfd8c50014dbbc00fd089f80509f44040b260e5f]
set_option maxHeartbeats 0 in
theorem s11l6_42:s11L6 s11d6_42:=s11g6 (s11h 484 617 [0x34163275a58c0c6f2c5c458b05cb150b140b130b120b110b100b0f0b0e0b0d0b0c0b0b0b0a0b0904b004bb026c0b080b070b060b050b041097604d826ffd1d30e2c0c2c08379602097604d83c2a580057f857f057e857e1d27082bec2be812b42be46fe9bd4c8af81dfa57b857b057a857a04249c23df8aed115c015ba324fe1,0xc859c059b859b059a88b340b3311640276d5b6961015fa15f23392bd4297029402cc827e04f96621660359c965e165c27c3270acc0b070a5c0a620b2d0659605900876e3ad2c188f29842cac2ca82ca42ca01fac7814afc0af41bedb964e164c164a672c902c8ce2c88f72c8468fd61640160a5b963e163c0cb1d0b1c1163616,0xfc859c08b5712e96ac16aa16a8488aa2e52cdc2c2ce2d4cd7cb521a2b548b510b360b503a58505a7859a85a705a685a605a585a505a4858e01bd057f025688e4af60a510b483b6e8e4adf068538b470b46114a392d142d102c24298c77d4acc3dcb430b1c0adf04b02dd9b6f4b420b410b400b3f0b3e0b3d0b3c0659d859d059,0x4b111167c162016ba74b670b660b6538b640b63198b243dcb450b3d0b2f06580052f05b105b085b01d1f4b4a0b3c0b240ae30b0f3b29782d7c2d782d742d702d6c1fb009c0f9bbca8b5a0b593a591856685a203f6059d859705960587057f857d1f32bdc2974271c1d74b3a0b0d13f5fe8acb0b583a5a4859c85918586052e84,0xb4017698ff96ee16ec16e636ff2d6c2d482d2c2cfc1968e16621652162e14ca16ea20f2d74e96e82b96e616e416e23163a27f43cb1d38ae00b160b010afb3a657c052905b801389d32dbc5d2d742d182cc02ca02c542990e2c5060fe8e98b6e0b6d24452db02d902c4c45b58977a1faffff6f54b630b6a0b690b1212e45b4097,0x170a170826f4b480b830b040b820b810b800b7f07ee115e85b96fc0fdc16fa16f816f6160816f47465a705a10595858188a68116f216ba7475d45a183f6819405968590858f05bc057085339c87ed03281907963c74b5d0b4d0b410b2a0b020a660b740b6c18b5c0b4c0]) (by decide+kernel)
def s11d6_43:=s11s 40 [0xe4fc614531febbfbe14cf4345819ec1e15dc0506367d73ccb0cf4c08364e6198b6e102c7d798c0e5606db05858126cbcc13d609db0a32530e31b36efe691421736ef043cdb1a3ddfd4008087f7]
set_option maxHeartbeats 0 in
theorem s11l6_43:s11L6 s11d6_43:=s11g6 (s11h 392 2226 [0x90ba80ba7065d305d285d205d185d105d085d00d4f9706011c173e173c1690172e171216f814c414a0173a0cb9c0b9b0b2014052e682e202dec49f08b86845e17320cb980b971a5c185cb053085ca85ca05c985c905c885c805c785c705c6861a811a0118171815f8160a1716186a5c505c485c41d30d49c20265c385c3029bd,0x70cd2f342f30e9796179417921736269790178e178c178a1788177e1786171616fc14c614a274acc008f0b320b970bc20bbf0b972dda5e0832f002efc69a6a5df1d2ef42ef02cc82c602eec2ee82ee42ee02edc2ed82ed42ed02ecc2ec81a2ec42ec062ebc2eb82eb4b7cac40a9f0b8a0b860b830b7d124f975834bab0baa0ba,0x7b017ac3316527b978a1750174e0cb8e0a650bde0bdd0b703a5e005e905ee05e88ba594056785e205e005d305d205cc05c685bf853205290ba5d288ba30bdb3a5ed05ec85aa05ec05d11d2f5c2a842ad82f582f542f502e842d4045e99d2e804c8bd21a5e885e180470566059905c6003784e11d1d0d9bee8b9c0bd03a5e785e,0xb940a68122de02fa4eaecbc20bc10b840b990a670be8117c223094bc10b840093174bd10b2a0b210bc60c252edc2ea82e742e4c2e442e1c2e102e08299827245d2ed82e482fa002482ed42e042f9c48bce0b553a5f305f285da05c808be40be311794245a885d985f11d2e3c2f8402442ec82e0045d485b81d97c017be16ca71,0x1b657696e6038c6030bb30144d08a03010300c3008300430002ffc2ff82ff42ff062fec2fe845fc858c0cd4d84c03b9b97f017ee17ec1eeabaee5fa85fa05f985f905f88d2c602eec2fc02fbc2fb82fb42fb02fac2ee862ee42e542de0432d98e97d417ca17c63316567b978e177017560c]) (by decide+kernel)
def s11d6_44:=s11s 40 [0x3450840db9a1880a72102da8e08210f188fc4040b1e0898cf872a06da0b0a049a7e152db9667df5dfdc133ea98d0436ef043ed22fdb1a63fd8c14dbbaa4c08714cfbef77f30298e930a6bc55d7efdc0087f]
set_option maxHeartbeats 0 in
theorem s11l6_44:s11L6 s11d6_44:=s11g6 (s11h 445 2498 [0x80307c3078498ff983a1838183616ee183418320cc180c170c160c150c1433a50dac69634180a17e4237cc130c121182206b834c100b190a690a69066078607060688c0c0aca13435c0b190bf138c0b0c0a0c091abb2b284dbfcb520c08116f0722dc0662b30b72d20023c2cc86960804fab983dbd2d740c9c02282b3009641,0x1844342360b320bfa33f1870159815c40cc3718c353dcc210c102dda5fc856f03aed8c3603751a61a858d9dc9e565861a08c1519a1ba86e58d85fa0c619856586190d63050303037e97e6230c4461801f30bc30b830b44e616061586150614861408c1c0c270c260c250c24036b0c230c221a610858d053504e5053504fd91f3,0xdcc420c3b0ac90a6c0c2813f5fe5ae85af85ff099f983817fa188a169e18883bad7cb770c1b0bfc0c430c4238c340c320c260c1a0c160c0d0c0903270b1c02470bf60c410c400c3f0c3e0c3d1a6128123812305a405fd861e058e0d30d8f7309030440bb0198763653584fe0611860c804780450940ead19874187206f414d6,0x96c31402dc0300c31245cc9e3313c1d3267e60f89a627034f3134313065af8b5a26983c18903bae4d312c2b2c1a461608c023a6218330ac304837e98021894159616b0189218901b987a187806f6187214d813961854183a182e181c1814672a138012d01bd85b1062386230576856486038138060005fb85fa8348c29174bff,0xf14dc011418c018be2317831744c56a89db31705d98b615b06bcc5a0c590c580ace0c380b270b220b1f1265ae9d8ace135371e62b9af31582c98b75c536862a862a059296fc591061f8330c4304c37ea30104f2b2cecc531dec61b858e9c6180610060c1c6078605862909e62881e58e9c13885fc032b2c30f830e830bc09c40,0x1ee632801e863216e6318631062c033184696405b]) (by decide+kernel)
def s11d6_45:=s11s 40 [0x6db05858126c13d609db0a32530e31b3123173180863634c4516227b029d84d2c0fb50c16d50827421ecaccc0bb8808163c11319f0e540db416140934fc2a5b77d72ccfbebbfb8267d11840c547f7]
set_option maxHeartbeats 0 in
theorem s11l6_45:s11L6 s11d6_45:=s11g6 (s11h 209 2773 [0x3b059499f5edc4fdcc37134cc601907a5d202fbc4cb2838c571bce63a8637862f8d6ec62e99f8c6e0c740c730c722dcc710c700bd344f398de18dc0dbeed798aa74b240c6d3dcb241bd798d844fdee45318431ac31a86cc5e0c5c0c560c541765ae85918133120aa31a41d7bfb9646718b415da18b218d07b98ce15ca6731981,0xa99247b9922192017f2172c7b991e34c8c0b050c7f0c8e02310232008f1a59011f6e33234699186792cc85ee645864506448634863f064406331ee643864316e63e86429ee64206311af320c32083204320031fc6b779e898f6846418fc18fa164e163e164a47db98f418ec18f818f67164c18f418f27b98f018ee0464122bc6,0xca23dcca10ca00c9f0c9e0c640c9d0c9c0c9b0c8106ba647064d1ee64c864c064b9ee64b05e4064a864a0d2f306990016900cc931b7a]) (by decide+kernel)
def s11d6_46:=s11s 40 [0x365d9afa3c3a084848662bf78202058f7defc44c67c395036d0585024d3f0a96dcb33efaefee099f54c68db945086cc7821f6c0d20d7d1864841242fef2ee6972bb0d16067b0cc5b708163ebcc308181ca7f7]
set_option maxHeartbeats 0 in
theorem s11l6_46:s11L6 s11d6_46:=s11g6 (s11h 317 3235 [0xbc8a8f9a156b588324c6b1358d6d5877a4bcab5ad6b584740adac9596e545c754fada211a89f109186d546b5d29ba8f5b355b2d76299dc5615bb8beeb091c091859d5b6e28badb848e3423606b68af2b6e03f035848e0f860846c0e9a15cab5baab9f5e53498f3f76bd44f57b57557dfdc8c979e432a653455f17dd148fbbc91,0x704d23454d51d6bc7538f2ce54e583311ad04b7353d58468e5ab2b2a6ab79668b39918c82a2d52d56938f232d15254bd31d99bd4663f719e96e97de7055af5fb3252da5dc9b94f2aa56b2584b39692bb09c073335ace8b4829130046e0dfe04d00cd488ebde6b5d78f881a92a55b4513188555f559b16735b99b959336aad684,0x18814a2cbd510b7e2b4548502ec11814a340a51290bcd194c84b42361c65b701c818a96ac11911e9aa728cfdc4d4a9cae2ab275759c7542aebc0a606c36d2a7afbd0aa3b31814c1a9432bcd25caa9aae1aab6aea59fcaed6695164271244d06b7b291320470]) (by decide+kernel)
def s11d6_47:=s11s 40 [0x3e5ccf580f7b1e300eb67c75d0654420cc57ef04040b1efbdf8898cf872a06da0b0a049a7e152db9667df5dfdc133ea98d18c9771091bb5c3fb01010f9e868a067a054afcb23df0488915234440bf7f6510e1a7f]
set_option maxHeartbeats 0 in
theorem s11l6_47:s11L6 s11d6_47:=s11g6 (s11h 411 2036 [0x24c847c704d63167434d14075af29dc344c2ce0e280434481968035234448f33c034182cdce453a86880d02c419a1e1a1c34b360d0d07467591e53a06860682859a8d342c2f4c50006850684868406838683068283a323802f02b142aa429cc27fc3410340c696801a041a021a00047819fe191c17382467f0319814a17360a6,0x12046c0cd230d22024733953484e9a401a3e046c1a3c1a3a1a381a36672a68d068c85849a1a998274d0a0bbb126669a3024c68485dd0b934d170b3e114f4014c2f78f33dc34202cf42cf064eae9b1d14f26bc0a606c689868603341c33f4318430ec2cec2ce42cb0345834545c9d18c22028c5da7ec24a780a760a530ce80a02,0x9684ba6f9629996161e1a6e1a6c04b41a6a234d0348809c034cc34c834c4e9a4819601a481a441994197c1976161c1a3415f414f6054424dd3733242c344fc25e0d303b96a9990161814f633f34bc331c2c2c34b834b4d7c27311a581a56198c74b0a0dcd2a0d290d280245375533143464349ce9a4c1a4a048e1a48048a16,0x930d54ae9cd2f0d2b0d290dcd263dcde68e06a406a38bffa6e6930660058b86a3012d812d06a288d440d430d420d410d28025f3abfcd250cb10b160d1b0afb176865c2710d403a132012d0692865f858a89982630b140d3f3a3a634f8c4559f9a7a16261a7874d3b35f4dbfcd3a317534e42c484b91a7004c474b111233302c4,0x66a886a806a791fb4d4e0d4d0d4c0d4b0d4a0bfa0df28533403478412d9d09680cf5dacbd4d23026e0cbc0c8f0b8538d233a12d8695012d194a999e1a3a1a8a1a7a71a6a654a6670bb3fe13b85bb06a2069d0dbfcd340d2c027332b5333445c25b3a98d4]) (by decide+kernel)
def s11d6_48:=s11s 40 [0xb33efaefee099f54c68db9463648dd9e590849f4198afde0808163df7bf11319f0e540db416140934fc2a5b72ccfbebbfb8267d531a086dde087da45c9fba1316106ae67df7bbfe45cc7416ab9af49d1fc4465c7f7]
set_option maxHeartbeats 0 in
theorem s11l6_48:s11L6 s11d6_48:=s11g6 (s11h 422 3402 [0xc035bc5923e0851ab4bb563d6cf51f4cb3d74758f9adc1ada1ad831ff35ac35a835a421a835a01f0019ace1acc1aca347d10d640d631649aa6146a26b106b086b008d5f164b4bb563d6cf5b3d466af06ae86ae0d1f24356c09bc5926a9029cd5a0d590d581abb09bcdfe4188a128cd570d560d551a38a86aa1d354c35481d341,0x86bf06b886b406b286ae06ac03a486aa8aca8914a6c306c286c206c186c10d35c009181d3854d4915360463d5a6c01ee6b786af84a2867aed8d8016cb4bc5641786138813806bf8d1f6435905dad935501184e204e01afc347d711ac61ab6744d7d0d7c0d7b0d7a0d790d6d0d78139aee1aec1aea1ae81ae61ad41ae4235c435,0x491f9c09c01a46bb894e5e9b100c7e60d760d603aa7a9b2604e01b241b221b201b9b041b022e929947e52d251f7835d435ac35983574356409685d26c786c706c69a24a655415595118fc8246ba0baa829b9b0e0f880fc65a2a6b98bfc74a0d8c15151f884cfcd6a1525362c36283624771f845af90d41ad22a6a6c406c386bf,0xe234d9a07ff1235f446ed68a9ba746b11cba8dd3fe98cd840768a9af81ac2754d509c409c023234fcbe56456d25d2d4d7b0d6e0d670d5e0d5a2666cc86cc03a586ab96e4a6556545235e85d184e01b0614ab68a9af204b654c75014d53644365c19b2c0ff2067a64cfcd6d0c48cd9507e90d941a3fb8b5f3fe98d6c0d901dd31,0xfb9b501b441b041b022d92894db50db42d05bf5489a02480d9d0d9b34c944abb09685b2133044a08db3075efee6c3826388a2c1ab682814c4c8b4229b641b4e1b621b601b5e1b5c1b5a5b9b581b561b541b521b501b4e09941b4c1b4a014a1b481b461b441ab01b421b4034d9f0d9e11b3a13ea9a7c5e3670366c5d938b3ca84,0x3620132083147ee6db050a]) (by decide+kernel)
def s11d6_49:=s11s 40 [0x77fc4d977101f280d140cf40a95f9647be091122a46888104f504ed7efeca24a438bf7f6d937d537cd0f2d1e451875127d2b26043315fbc10102c7bef7e22633e1ca81b682c281265f88481527f7]
set_option maxHeartbeats 0 in
theorem s11l6_49:s11L6 s11d6_49:=s11g6 (s11h 307 3248 [0x9ad4246024a1376e1319b641b5c1b581b487295a9792bf0d74d2604c63dd8d840d260ec51fb884fdc4c60dab0da30dc20dc1394ad4a44d812486cf8c6ce0bb1d04b61a4a2e2254370036fc1d7bfb84cd830d250ec533d87854dbe3dc4ca0d580cec0daa0d9e11b7a1b78319647b9b761b741b7219e25b9b521b701b6e17a61b7,0xbba1bb8077a1b9a1bb62caa6ed06ec812786ec06e606e4826506dd06ea86e686eb9ee6e306eb05e98dd50dd43dc3bd03bc0419126374c3748106437342a14dd108370dd00dcf0dce0dcd03f43dd337b9b7e31b980994077a1b9631b96236f06f7372836e80ef43724637204e6e406e39ee6e316e6db89b3714f73710370c0908,0x21318cfaf37b837a43784374cdd2b3af257e6d744c804c63ddbdcde00dd237cf595a15cd537d037cc97546644e81288993a73550d1e32ed7f898e2e15d446f906f883af737c0f75954a85b737bc37b8377c37b437b037ac1a4cf737a837a437a0379c379856e6ef06f286f20930e992e9bc61bc41bc21bc01bbe1bbc3d6b0129,0x1da38006dfe6ff86ff06e8867d86fe917ab0ddc56e5db76ff637f037ec374033e8378c46fd06fc8931bf01bee1bc431bec1bea]) (by decide+kernel)
def s11d6_50:=s11s 40 [0x38210a51a36b5fbf70bf5fbf70c946cbf1bf2f4e080813e7dc1050a8e083c54fdb049ade70b33fc103fd3f3881378808163698c2ccfbeb8267ce365bddfc436287d7b8211b165a382085ddb27efddefdb050b310877]
set_option maxHeartbeats 0 in
theorem s11l6_50:s11L6 s11d6_50:=s11g6 (s11h 305 2509 [0x1f0e1a0e1e0bd3274b9adfab85990e1d0e1c0e1b18ad50e1a03bd37fa386448e181327385c385838540b2c3684b75d3850384c1658ed1c241c2231c201bf81b4219a41bfa3077a19641c1e1c1c27381c38346b6c706070596fde38283824e382019c0e316a41c0c2b9c0a6b9c081c06249edfa6d0067e06688d380838042a081,0xbb3890cec6d203387438486383c3810e38883888460587001cc6d1866a070e06ad0708865a0707070186e9833880385c6382837fc46fce210da20cd30e210e1b0d590e100cb30a830df9ba419fa1c3e1c2c31c1218141bfc15ae150624711870f0c7068930832014a37665a87fd8ad80b7711c441c421b9a34e1a18e070e200e,0xd638e8ece390e300e380e3715ce3635db6fdece71a8bb5c71a07199cdb7e950e1c645bf5d9c621c60150e33077a34cb237fb15aa16a41c5e1c5c1c5a334c960bcb12e38a838a44c713864a85e50542898e2c0e2819734e2b0e2a0e280a8517671207130c9734c940bc90a840e290a8412389464d6638a0389c38984c01b07128,0x131c801c7e1c7c75baeb1c7a2ed72638f038eceb75]) (by decide+kernel)
def s11d6_51:=s11s 40 [0x699fd7efdc6f57efdc6ecbf0d16067ade202058f044c67db06db024daf2ccfbeb8267df9d5310146bdb056b034c4143e7dc1043be511c10422a513f7eeefff0a31fbbbfba28db84da7e102c2ccf9494d785c885f]
set_option maxHeartbeats 0 in
theorem s11l6_51:s11L6 s11d6_51:=s11g6 (s11h 426 3021 [0x2a07298726061383a636943758103433545155fe5394839443940393c6ed0354c7fce4e0e4d0e4c0dda0d020e4b145548dd90e4a0e4918f554998dd80cff38ffb1c901c8e05721c7a1c72238e038d047178bb391838fc38ec471a871888e2e1767229c8dd51a720871f071b0716871187220721872107208c6ea01f80d325c1e,0x9d439d0ed31ecaa22a4c0528739873907fd1ce22473808e68171af01cde1cdc1cda0baa1cd80e8cd61a64c02735815c0a22b8cbda09bc39a839a439a0399c63998392036983358392c51152602943994399032d4398c3988e3718104439843980397c39785c9d8e5d0e5c3b472d9c8ddb11cb41cb235693960395c3958472a87,0x72e1d24e4d0c5c0e880e870da70cd7145539ec3a183a1463a10377c34185154e4c0e8318e820e810dde0d051c75419571d001cfe2375cf6d44140cfe0c9a078bd31bba1a081ce61cca71cb41c947673f073e88e7c0e7b0ddc0d0311ce41cc831cb21c921cf41cf219320a39e048e7713b32664cd41d51b55115c65e09e839d83,0xa4c47491724e50391d1c31b5619b61cea1a8a1cd21b381d221cc41cae1d1a1cfa649393c5c9a748074788daa0cda0d3d0e680e56191d1c1d16236a433646399c09bc39543a343a103784342039e839bce397439385d9d181d162e7ce210da80cd81445388439d034d43998366c3a283a244cc7409cf9bc01a0e288a73c87370c,0x932bdbf7b92eae4b93537eed6fd4bdd9bd7a4caecadfad4b8bd757331bc61a1476dc74b08e950de20d093b3a3c3a1c36b0337039d839a8e398c39605d9d2823a08e388838883]) (by decide+kernel)
def s11d6_52:=s11s 40 [0xfae595f108951f5ed139a20412340cd5f844a02055768126d3f25b844884040b3ed824d6f7d768599fe481dabf1c11f44040b1b4c61667df5c133ed1035ef7e81135e10a9b04238220ed1a65d428d21059a8e088397f]
set_option maxHeartbeats 0 in
theorem s11l6_52:s11L6 s11d6_52:=s11g6 (s11h 293 3170 [0xf8ff9dab6e36379c4b7fb6dd1253a843a803a7c1fdc33ac144d475cb3867a3a08474d874c1cc74f0b973f3a703a0443fb06860f33a683a5c63178e9c39fae63a783a744b9770aaf23a705c9ce9b0e9a0de51853330acd4ba74c89ce981a91d2e2e9bc81a160a4c993243d7ae1af75c6e3a61f7686b86bdc6bb5c5ebbdfadeebb,0x344017495766d786c48696866f8e9aa4755875486d70695893a8a7560b5f3aac3aa83aa07554ea90ea80dad0cde1d6568fb71d6be8dea07f804cf0d0f0504a22abf2ba4bc5eb91d423a6a7539d8e98ea31263a983a80751523a983a8837a4133849d753a945af97ae474f074f9dbaea75211fcea30ea238de80d0e113575563,0x1d08237b813446d73f47568933f66f9fb1d5e1d3a2e7e757874188deb0eae1a8657f55c973f5ce92b0d1bda261a4c49ac8af5df9d5a26637ac68162758e537b]) (by decide+kernel)
def s11d6_53:=s11s 40 [0x687c53ef5de7c3958126cdca04d7cc213778203958d824d9b9998133fb9330fe202058f044c67db06db024daf2ccfbeb8244c6c162c10d10cf888a24744709f997a263fd77f09744cf55040b2e4e6819a3b88541027df]
set_option maxHeartbeats 0 in
theorem s11l6_53:s11L6 s11d6_53:=s11g6 (s11h 359 2707 [0x31a02d5ce6e499f3ad048ec23933ecbb5f3acc4b96be9cec10ec0184d30b56199b6e75f875f09cebd19a3ede9a513482d54e4cfc693af03aec3ae863ae43ae03adc3ad86a6d4cf00c670b541b97157a24c8eb511d681d6631d0e236c834bcceb9f9d62267fcfce860d8b0ce20db00eb204eb10eb00db00ce00db10ce105b3f3f,0xbe434ecd18dfa7660999a974df10d140c690ae804ec7199f6e48ebc176cdcb8ecb0eca0ec10b740ebf0c0b11d8c31d921d761d8a1d8416d81d7c263b203b1c475d0c8ec611d88110ac75c87628ccfaed7ceb811d8833f4ca9a2604ce9c0ea50ec30ec00b5c0ebd0c0a0eb70eb51b8e9c19f13a903ad81d768df0299513503448,0x9b0edc0edb0cb30668dcdb50ce50ed60a676d076c88270025a3b3b583b603b5c4138012d1d9dac2e9b6819c81dac1cc33d74db30ce31268c490aec123b54476a07698933733e2769075b05e8ed10ed018c480aeb38ec4173f13737d0345831ac2ba813b3c49faff2b2c2d74ecece13f5fe56585ae9df4df30d150c6a0ae90591,0x4c636062505af05770131d766db06c9869b0674863685b0021315d996004e004b419d01aeabb426309faff02982b342b2c2d742bb435d791dba33e6c886738133b743b883b843b8034d43b7c35643adc3b783b743b745cfce8b0d900ce60d]) (by decide+kernel)
def s11d6_54:=s11s 40 [0xf04040b3ed839436daf61b21079281167efd8979fbf63aa3f3131086c2c2102cfbfb12f3fbfb103aa85da08141dfc4040b1e0898cfb61616072b5e166126db976a102afc6bd6e4ca835ebf2c91f44072b1e080db63a1615080932c7df]
set_option maxHeartbeats 0 in
theorem s11l6_54:s11L6 s11d6_54:=s11g6 (s11h 340 3750 [0x29de81de61de4263bc4f9d4ef01a6c777876e875c893273bb83b703b95a0a54c1378cd4bbb34e7768d48edb174ef56f160b5f76b78f59d9b3f55aff75cb5fefa02e71d30ffe35eb9f4154b8eeb18eb80ec50ccc6eba12b36c8677603a67e77589933e775077487740871c2e86a7738b5f48ee319f3b983b94799dc871dc60b3f,0x786e54efc1d49d8a77d903a9df41de671d8a89289ba372b03ada2ade3fe55096e77c877c077288ed52495b0429dee153a153a0d8ed55b55410b692adfedb7fc14ed11a35560a0c64938e997526855471da03baea8d97b756f9946112ff913e050424dc77907558cfceef0ec6131894294eee0eed1f253bbc4c77b077a87719f5,0x863bc41a3a5573e8ad5de8af4f04177275d7c55dfce53a95b7552caf68a99f5ffc3a71a7751daa9e061e04464a7749192cb4b9e2f6aabff8b5a71dd028cd4f011a3519ae7aa992681587067aed1d6a88aad6adc2c0ab67af267cefe0efa0ef910e065b414f0016be91de433e77e877c0b33bfc3bf83bf43bd03bc03b982a782a,0xec70bcc08b672b276433c101d33f3c144c77587848b4a9e101e0e1dec1e0c1e0a23ae]) (by decide+kernel)
def s11d6_55:=s11s 40 [0x85547237e537dd0ca50d8d0ccc84143a38212651a4975fbf71255fbf719f4147410b461544675fbc21f624db108e633e9368846210b6411580970fc4040b1b4c0e563a2db627d872b3e5b284563f880970e53ef586c1e4bf]
set_option maxHeartbeats 0 in
theorem s11l6_55:s11L6 s11d6_55:=s11g6 (s11h 310 3850 [0x92a2ad1637ec494ccba91baa2b0eabc94dd12a7666d050e342891ecb26eb057a35619187fe45001430c86481ffb4a4e006c135cdaa4a6432424426e528cdb5529a412c426a4867aed2a2abc2ba0b0eacd6b9a2f2e5d9cd269b24d38ae967417345666db8acd3ae9666dbaeea27199a28acd974ae8c8cbd7266f58f4a43ccefd6,0x5cc959fa4a945acfd7696bec22760d9dd7315e4b5f5c5e8895649944eb136cfe7851499fb37cfd2d7d0e5aa92a89d425c5eb5f5c9d309d2660addada2b6148144ec066f5c99480104e832a5ee6b98b9aaad7fba65aff75ed44e733651d76a64509c4096c87d4acf3a55eed70d5358814504e204b676b09c4096c5d1ed5058755,0x6e6fa18c8d1198b62efcbbed72ee5da75dae64972b52d9690b0ad2758214bd114aa78]) (by decide+kernel)
def s11d6_56:=s11s 40 [0x810a23641882900109a8e47c620a400485a393f24d44af6290f323f28af188290011268e4fc127d1220428bf148fec026ffa0c3f8c3864f4127d12204dfd4dfb4608511b2fdfd8a5f801557b]
set_option maxHeartbeats 0 in
theorem s11l6_56:s11L6 s11d6_56:=s11g6 (s11h 284 3884 [0x276ae7c626b5a61c1557629a3dfff594c4af205ab4c3da4da693f0170e99f0c5a2c2cc2993477f197257c62da59bba65d2f4d43afc2d1b76c4a7ded95bb476217257dbdec571f80b42d7da10d85ffcb3c9886a37621d38cb10d00fb4221596b92bedda0900b7a9ae5da16c4dc587ab38f16a4d762a3d0f308cddd20cbc6ce63d,0x19e8a6a26be42866336e7f263dc1315331e39b70f2eb76eb6e179b6c2bd75a79b8794db771d71e87b04ddede2d9cd7d14be4eedc797a60cf4c39e984bd332e4cf8d4c514ee6b9f5ffc5ad1863a398e99268158373]) (by decide+kernel)
def s11d6_57:=s11s 40 [0xff631b7a4299f7deefe61898535e2aebf74f8533d00799fb09393f04cf8c5ec00a6dde0008cf4133e89881b77f37fb0039b70a542152fc636e2823dbb10f1c8fc133a898518d9829801818ec90c7811ec1430c9e89aa25f]
set_option maxHeartbeats 0 in
theorem s11l6_57:s11L6 s11d6_57:=s11g6 (s11h 276 3940 [0x7e13fd6f9f021f00379cb220f7f1e63772d2c7c6ee266a58ccf32b8a9f66c656709f66c79629efc7159c658a7bd84e188a9c124a27d8e5af93ea2cfc7be84fa07be04f987bd891ef42ea5927c88ffb4ee02d04e109a49f11767bb8bb3de44f2a64f76154a893dd45da993de047bb88f760f7538763dac69a6d33e7ba0333dcc1,0xecf850f88077503281079f1a7d8a825b48cd8acaecf8c130baa14d8f8b0dcf810f8a005c17f96ba16bc2196f29f6f3959815a627ce63732d0c643e2849a37cccb484b20ec43a93e24e9f101f042599bc05b026c3a58208e5c49f02715da15dc614a7c38d3c2d4af20f861715ce618a7c287c207c187c10b5fdbe62476f0b270f,0x1f00379cac80f7f04616e87ca08df8f9013c6d65a1bb07cb87bd02afc749cf960aca135c4c7c547cacb1f2a1f282bfe63e3c11b3951f0db06b7bf8fb1f1c08d9cb435d12bf47c981360b2c373e4808a04d1d583e44773e40373e3c3e3845148d]) (by decide+kernel)
def s11d6_58:=s11s 40 [0x3ce82b2829a4f2423f04cbb46000cdb863a0acafdfdbc0a341b0afdfec20c8e88e17ed825c23dbd08b2fd0226bc21536047a09cc7f4051aff88e823d1a62b2fdb146bc28531047a34c5ad91f8218cf853a0b6847a0bdc623f04cfa26201411e7f7]
set_option maxHeartbeats 0 in
theorem s11l6_58:s11L6 s11d6_58:=s11g6 (s11h 251 1076 [0x8c3bf875707a3079a875791f3dc063a0cedb98ad80c5b3b51f3e6c47be87b787ab8c7fcb7711ef82e7d0baa1ff65cb9f47b70c7cc9f6af315aa15ac25fa29f3423db46dfe5a906fd2d6bbfd8f990f990acd0c6c0ad40f6c0f5318f543bbe6396c6edcad30f7b0f97174f920acb0c4a0f450f3413f13e603dac313413da831141,0x641f461f622cfc98fb00fa20faf38fae11f5a1f5027cfac2c953eac3ea83e80e3ea46f1f500de0592a7d387d30b397ae4c7d287d219d23e8c8ffc453e8851e9bc7d09da8f4b86fd0fa00f7438f381a7cf88f7318f590f9e08f53d243cdc67cf980f870a4e0f470f9d133e997267db98eaf12bf63e703dc8e3cd86c9947c307b8,0x3f04445807e01d3efc3ef8627303ef43ef03eec22bc622b83ee83ee469f70222b423003edc3ed83ed44df46fa2c853ec43eb83ea41bfc47d3089c60fa50fa13b8fb40fad0fb30fa41b8f69f501f]) (by decide+kernel)
def s11d6_59:=s11s 40 [0x344409c069c02862e8c668c62885e827a82768512521c46cbf7f631052fdfd8e4d09117eff422302fc2a5b72ccfbebbfb8267d531a3c6dcc5d10bcbf7f318c00db840cdea19a21893c0c77f]
set_option maxHeartbeats 0 in
theorem s11l6_59:s11L6 s11d6_59:=s11g6 (s11h 310 2225 [0x3ee427183ee43eb83ea4e291c29581d091927789cb09c7114ac0a23200334e3f2c16231c6fa7e787e707e68246307d687e607e587e09cbb273c3f2827383f2444e687de8c4e607e280b787dc05221c36e46100b78d3ee06fa7e40d84fa46087e38d3ea03f18e89f8a00c424f3853eb01cf59cbaecb8d98fc43a3a63f0c3f081,0x17238fa00fe01bcf9a863805d6119e02e420b581d374fdf272547ef0c16487ee87ee09173f6c3f683f643f6041bc86f86d4fd70fd63415081cee82a0318bf284d82fca14889bef4fd5028f0a460171026c0511982271059fac3d91960f89c40fcc11f921fa81fa631fa41fa209f8c1690a88605c02328230c2b214680b81d3f4,0xfd86ef173fcce3f6c3fd447f608fc23a7fa07f98c7ed07f91d6e47f807de07f89d3f6463fc03f6045d2e9fde2f72ecc20c07f70c7f687f6093774feb3907ea1fd4743be074dc7f49d0f2860fd80eec3f9c29103f5c05cc5dd2979a7f38839508d00173137dd194fe81a7f381bc87f31d3f943f90e3f8c3f887cd4fe1127cfd60,0x3a7fd87fd0521109a9ff21ff01fc47f2bc8ff73bfd2b17cfd3]) (by decide+kernel)
def s11d6_60:=s11s 40 [0x120636ee89fd8613219f7def7f202358e83f6435ef3a5f861b002ee19737a8668862818e83ce82b25205351f8265da300066dc31d05657efee4564fc4653efbff2fc3a55eff70064068a067a054afcb23df048889e2a7f]
set_option maxHeartbeats 0 in
theorem s11l6_60:s11L6 s11d6_60:=s11g6 (s11h 421 4030 [0x2bb097201620142402466ed0ae82b7e4020b7401c15c04b92662e93200c200a2e480208018801080085d1715e82f59cffd0ffa12ba7374d9bcfdd08d2057a3bd493b71fd0770d4033bede7f407f187f01c4e20523826207ee02578bfc17408d108a402960174192637eb65c4c310003a3a63ffc3ff83ff44ecd89841ff825d1,0x1d32ec9c4100b100839b5afa03c201e2014376e80e880c080a9d4048403448048d59f93055e7cd6bfd3403859d01c101b1018100709ca034720322030117c379d01710162dd01406808880605e4bd202a2445e89014057812e404c403c4048401e045e00bb0b900e10110577026539010100f07640384b930e900d1222ec4806,0x1d046d081c84e2881908160901b1b5340e05d938a139a139811b22481b8c81589036126fa81a8dbb91ac2068206620640fbe750181a81888180817881708168816081583ef852c845699d240a846e920522ea050204e204c1bb5025033d32ce81209023068110b340846ad7c9ce132040203e26122fc05dc40640998404c4040,0xa08178c81b1df44d051188dd1903e1039102e167ea0a0209e209c209a2098209620664692960446a00bc082508248824082388150c81491f405c99b4a490a5810241046190451044104309cf12084204820403139c2082208011b8207e207c206e2066205a02f0240706ccd03d103c10320a5708db08d31202c54da52b881d88,0x8d701791bce825881e03f016ef3d9b5240d0488d51264d89a5cc46f081f881]) (by decide+kernel)
def s11d6_61:=s11s 40 [0x186afdfe870864068a067a054afcb23df04889152344408510e2fdfdbf718bf1cbbd09117e4fe8613213ee3ef9011abf69f787eafdfb8047c5f854b6e599f7d77f704cfaa6343de406187f3]
set_option maxHeartbeats 0 in
theorem s11l6_61:s11L6 s11d6_61:=s11g6 (s11h 406 4178 [0xe1375bb854a2691ca2442587e71138c67ea23902328e47e612e938c70ac8e308d808a50297017a3e6624e4a294b293cad6c3f283ef0a242a31817a18cba918bf927d78a4c0a5a09f5271023884ae6dd1f9037452d0470993272c271c11f8c5c2bd04700b39391f8861285dd646f8b5f12123f082b39293128a41790a4a09a51e,0x333e247829a02a60c48e0a344625a56759dcdb68e0421bf44da4d0cf4c35d894c2cd66c29f166d31d720f49a5a40ca0dd873b257e49ea7731d75a6e2848cb3138a1492251f0a606b2c29e0527181cc019674d47c8ca4d798a6b4d80e5050e4dab414e9c235c334a6693726c3c2d18a4d614c8bad0a94118b63c4568ee1ebeb52,0xa4c4730c4740d5dece2996473828475cdda60cf4cc2b93452760334ce91bb6c6e9d189571d751b819a2e118cde63c9a296c9c60a4c06ed02a108ca2728cca760330ee453cc0650efb78f27e1538c3a4ec6fd14c84623a65c9a235b26037866b0ae4d15c8463850870b18a4a167a9909]) (by decide+kernel)
def s11d6_62:=s11s 40 [0x14578a4003ce88e2124c3f28d7800cdb8638f3a5e5669f0915ba38a249afc60c327a58be2b2815e57218bc7ed95e310520041c3f8ac9667cae518bd3f6cd78c50ac800c7cdc127ce2bc520014d430f061a1f8265ca30e35e00336e2b229a97987867f]
set_option maxHeartbeats 0 in
theorem s11l6_62:s11L6 s11d6_62:=s11g6 (s11h 341 4243 [0x92ee1b25dc2b43c28570ad7c530ebeb852fa45782b9977374c8353a156744e78c2b89ce397139a734e85e2730e615dc990cf8749359a4c3a1499352614c2c4570be4db05523249c74cba9342aa0799bd4b986112ff914c055004c8eb075f64bd44ea6ae6b86e69849c508ea17335ccd2d0cd2e1e23a4489c51748e73938b6d5d,0x5af793b626989159c593c64ec039c48b0183fa2349930eb9337bc3c99bd4b9200a27369ccd8eca49f466696747f289cf9a6a6450a42911e008e89753e952e4290a445483a25952e574cdc477847683ae9adf5b92623b0623b86aef21485223b42f47baae49d36334349389fcf5f1d14d0f2ca6908cd]) (by decide+kernel)
def s11d6_63:=s11s 40 [0x1fb845a04fa060a7e51af18a88c4335004316dddc518157e242193d049f549295e310520041c18e852203547f10af2ccfbeb8267d534f298d9af18c0018edbba41d6702abe18e1eedb948a06aa7fa191031daf0970c9f8f3965f]
set_option maxHeartbeats 0 in
theorem s11l6_63:s11L6 s11d6_63:=s11g6 (s11h 314 4290 [0x43602f5c90d3121ae21ac219e1eca866845291ec2e2695115296ce4354296c4cb39eea866047a889b54b90d408f41299e434ce66ceb90d2121a0750ce10cb10d1124340488f30744e29fca972ed317a6cecbb4c867886704790d3fd4bd7219a2198321962194223c439f0eb89d54015325c98a4e10c9124310574311d33f4afe,0xb6deb72623dc447c8def067aec8f8121d225c19e90e510e3190bf4870886f8c90e4387486f0921d0264990dd10e7172412cb3b72e4398439443904f376a1b8067a65dc1ec937750e010db08b110e3167e438848150e1121c07055a274d8e9a144886f886f086e8c9b90dd10dc10db190d806461ff9150055821b4265c90d9126,0x4791c04293c4cfa1d821ec33e5278b5f48780162838008760982b93864810f5190ef1321e8109c21b2705823790f3190f22263a643c4ce878087788771dd43b443b043ac59d1ba1d22e23e843a85d23e0571]) (by decide+kernel)
def s11d6_64:=s11s 40 [0x1298718d9b77f508c60dba80cba802741aebb80a0c7800f33f612717e152dbbeb9667df5dfdc133e898a98d1881b77f318c14db846280cbe8020d74fc132ed1800736e14a9f946bc6300686dfc065f]
set_option maxHeartbeats 0 in
theorem s11l6_64:s11L6 s11d6_64:=s11g6 (s11h 344 4063 [0xcc3690091bd442c774428ea21222100fbe220e220c220a220822060fbe21f826ea204220237f01bc7737440043fc43f86d0fd19a87e0ee5301d3743ec6ca5f23fe93f4243e044e5847d80be093b97f287187f182915da7721f43b9285c3f886d0f923de4a1b1ceb50f81674b930e990f7121e42487689115421b40e907c052e,0xdc652f088d888d1d6c8b90a5e0dd11909c711181222e222c222a3645c088204508151088109114111308fd017f10fe10fb2de833838185ae852e83a22dc43a4e939622247788b60a5d0a281144e222275110110f33916a242d8ef510e35f2734443422d04430484685131dce8818880887e85660bbd9d11665b91f802fc144a2,0x510fd0a253aee892089188910890888f848180c008900d0a94447c6240844784868884c080e86649c83aee52f86e88e8da2383b8fbe74a6033a20e14d01ba271ce8e910b09c912299c447f8906806ce12e442ce938e7220c14cc220022302ec9cf0b49476222e22734429c642a022e844e38967576d10508fe190c410a610ff0,0xc4828d44ecea274244e4e92082270226e0e10226c226a22682266226422622260225e22061166747fa2482246223820d40e0e0fde0fbe225c75224416083512d112c0a5108b23a15288908c89588951c894888096e45903fd223e3ba0d20e0c7406f112811271126112]) (by decide+kernel)
def s11d6_65:=s11s 40 [0x1660265d131a0c6dc29d3f0a96dcb33efaefee099f54c68c1829b77549810e299f7deefe60531d2614d78aba7eb9428a257d0c43d6291f868b033d83c2bb80a0c74fae799619e98106c9cc13d609d98006287f7]
set_option maxHeartbeats 0 in
theorem s11l6_65:s11L6 s11d6_65:=s11g6 (s11h 326 4412 [0x625679315d9394139a146e0ad63ef8f31d6029ac0de4148574070219530188fc7adfd13ee345a1bc8296d8f56b5b17944e499fab49b4f3969242064526e34534089c93a4838915560978a67026d33ef179332724f49f92418060c472b64df51c242de029985d31227e51c8a4e67a2b2b2969b48f49cacbc9b96e88d7ba14ba2b,0xfd294d82cc9c72e48fc61434122ab3e4d0fc43be99128cc5af939e64c7e1018518d56b79da64647e03dc97ad5291216326b1ca97139674d77aa4b49e9272c5f32725e7a2b5b4d79256f8a94d4312140308241f295453c7c36d18556959414d40ac9cf124aa50a97cac5ea8aedcc4ee7f35da929a4242441af0bf2b4a69164e51,0x4870c8cd51ae6ee8ebdf890d01880fd52b3441344e3892deab92a5ccde720173f2e0a2c98ce55c989cb1259a1f9ceb4cac8fcc749cb33cac90c018609253595de1bf0c7a959614d82cf664251592f37257c3f283ef05a42a30dc9d93d234926ba3f21c]) (by decide+kernel)
def s11d6_66:=s11s 40 [0x1494d785ca7c2fd1fb8648645fd0d20fa7e70b33fc13f3881af1cd0cbd68aec323d587e599f7d704cf9c53628d7bc6c142c7eeeff89b36e1f2191c6c60e8e3623252fca32530e31b3029d81f6db91bb1fd7006187f7]
set_option maxHeartbeats 0 in
theorem s11l6_66:s11L6 s11d6_66:=s11g6 (s11h 305 4105 [0x34462c462866fac48a00c79c8c488c40d2d482a08ed18711860a820a2d1b9bbb461464cbb7fb2460c4610208c063861d271d32e8b3272306262730460846042f4c9276d7459637f9226031a72e460044e68c0c60bdd17f3917e091219bce89b08be96e48888be1c0c5889d006d99f917b006612e6eeab7e019848bd82adf9bb7,0x65d950a211e12342326232a22fa2272150a2ec3c3104950a23282326232022f82270264648426865cd5d9232150a21340e9137399bc972461c42c45c8c10c8c788c7848b886989038118038a831160118618a83132e46046464446342458464048c20c8c788c608c1893231c2318231a122a0320274d2b544cdd5c3a64630627,0x4c8ce08cd88cd08cb88c88919b1244ec4891f10e71264d3f2972466866ea448f09326a5c8cc8cdf491d134a873b46602a1c48cb89109a25c93aea5c8cb0543048e1c99beb1240150c24654ec91b1194172]) (by decide+kernel)
def s11d6_67:=s11s 40 [0x342ccff240ed41fd4fc12065c215362fcdbc32f78247038fc6f506ec32ddda43b987e1a2c0cf6bcb33efae099f7e754c4051af7415ac0d328cfbaf8518fdddfdd36e56a518ff5bfc26c3143ef5a4a5288e062167288fc34a2c7df]
set_option maxHeartbeats 0 in
theorem s11l6_67:s11L6 s11d6_67:=s11g6 (s11h 401 4509 [0xcde7273cb998965b4e84ad1244032432c40e1cf52ddc2a20ec9ca05654491da9510143e325f0cfa6c99bb5857230ad329e72b2a241ec742030e1abc8a5448c859971ff65a5ad336a91d27666a09e8ee4ede727385ad6b32728e72c954a58297a381592b6a93bbae0ae03feb2714273c454486f2a08acdcbf9f12427259a79ae1,0x75ee43f0992749875d4b9737d6249c4cdda4b29858576c9256680ab2f9f65a572594b85d4924c25aa5460ea56524d4a7ed534f1cca8c198af5d9a16293c8a589250a8b1266a5fb54d2b454597343286ab0a66a89ca190c97a2115224904a1abaaa90fcd73ed8c4f249659f2bdcaa7d979ce8e58bd12460326265cea2a456c1dc,0x6ca8d19f5982a547894b575549cf124a94a4200de393139a33acad1a9ce67ca8e0a0a12a9a098cd24f55125a0e94c54b851258274615b6489ca1311ce337a29911cc12563baef0e88c54cbb49dd55c93730f92e1d325cc3ee5ee4948999a3a66eae4cdd24a064d4b8]) (by decide+kernel)
def s11d6_68:=s11s 40 [0x3fb0bb1c833342875f892a0cfadc51d042c3231a87ad1f8d7a6fb9999971896090b2a6220997cc9bee66667c6258242099ddc9993f2ccfbeb8244c74162c10d44cff4470bf0cd4dd51665c48d03357e11297e483fab708927da062c7d7]
set_option maxHeartbeats 0 in
theorem s11l6_68:s11L6 s11d6_68:=s11g6 (s11h 406 4561 [0x132f463aa449d0951576152e5d898eac89391aec28eb8518ea86292700eb95057615649b8cefd2a4cf9926a2649d754826cbb95dbb88ed0ec5d76b7d61e499152611d83baef126625f56045e2a4824c85f960652a3c181157e58114493117e58754a0c0a8e12b9261aa45490892f129aaeb2a5c5324b84cf8b043aea54682b5f,0xa4824e18866c32c26bc987584550a270c424a50cb9262561254b833d0928a1288373bf78a9618a981264a10dcd8f1396138e128076ef16272c271c5cc3c54b87325041b7b7572c9264a8a44e18857138617a250058e4c8542b893e1b9b1e447c06fd6499711ee152c127a373bf7893b15151c38454a9d13109980a33f13c54a9,0x15af5eb5d3db94ddc63db15bbb30a65c2c8585261ee59d4c92a8265c93dea5e8570e8a35254c49ef55c52292a424fccf92ace29a3c9142a51a8a254417b5796457bd474c9653144a99fa4c9a297326bd8bc512a44a803ace93253825344ef573454c0b2992920a63d478262b399298129630c28add5c54b898858557964]) (by decide+kernel)
def s11d6_69:=s11s 40 [0x7ee166393f049b43541c5428b43715d824fbfb18bf148fec02fc708daeda43511b41c50d14588da1b88fc126c86d070d047d0a7d76082ed3ee05d90da381763868d08f85da3453ebf7f6317efec52fdfd800bb7f]
set_option maxHeartbeats 0 in
theorem s11l6_69:s11L6 s11d6_69:=s11g6 (s11h 480 4612 [0x7ba4eb975bb749b652544f2ea1b9919452a255c4df90eb8a7eacdb4b2ee293899a949da3ddd2bb0ad74fc253771b799939452964de3de4213b7b9a19392c3a4fc6a5b6c7b62732b2ef1e2b398fba1d714f1e765746dc5b999b94ed6fd42b6d2b89ba1d714fdc9c78bb8ae26b947a57615ae9f85a6eed6e85b15f5997576e3331,0x36d4ec94cedda311d27e56e90a4b36c7a6b0e93f0ebaddbb5ba6f46b4c3a4eb975aee95d856ba761609b6cb69bc7adcdd436edee1d27e4d51fc982673a9f4c4e693a9909f743ae29e3fa7d89db8ada7934ae26e875c53f4e71f33774aec2b5d3b08cddc276eb299cd3c8f44a6735ebd6ba7b717718fe41369f5cc9c9e94f26a5,0x2d77e75eb5d3db8bb8ce3d37af16da95dba6098cd26f31f75ae9dadd0cd66d59f46b4c3a4eb9753bb52bb0ad74e85a663d09db88cda35b0e93f2b75338f6f04ca69389aa9ecf8554f67deeb5d3b6dfa2de8c5b4c3a4eb97526bba57615ae9d0f2fa36e9]) (by decide+kernel)
def s11d6_70:=s11s 40 [0x41da13f3194b950a10da128a1b8addeb824f8c47ee297efdc02fc71dc3dcc653ed15087ba344a21ee9f923a5c8050715047d093d6e48e5f7ae166093ed100a0e2a08f859a3449ebf7ee317efdc52fdfb800b37f]
set_option maxHeartbeats 0 in
theorem s11l6_70:s11L6 s11d6_70:=s11g6 (s11h 500 4705 [0x2126250cab9f713124a50ca69e4996ba76d34aee29b71f7129e09f99a98fb71375b5e68a572ea642ba2ef6e4e6d3432764626a58749f9369363c75e2d189929b78f42b6fbad74f1e3d2936e9bf71633726664e63d0af1c8ab89ba1d714eddbf31e525dd279bada246527677ea57615ae9d879dd9e76eb6afab983d745dc57131,0xf93ba42a3e269725a453a9f2618b698749d70ebad77e16d27e4c6e2df452bf0ad74eee134b6d1bc7a2ccee987a2de4c1319c4f2623329c4fa7eeb5d3c7f4fb13b742b69e4d5c4dd0eb8a7e9ce3e66ee95d856ba76119bb84edd65339a591e894ce6bd7ad74f6e2ee31e3a6199cda733c99193929a5314d26f3a9a609c19c5313,0x416b03a6411683a647379f26571e643ae29d1b884d26da4fa2bdd275cbaadfbacaec2b5d3b54c58426ee2136fa2c3a4fc9dd54e3f972e9959e6649ccd9b92d9909e4d5ee93ae5d56e9735cc9f5252cae26ec875c53b6efd137161a7b6b977acaec2b5d3f2f9262ee935bea661eec9f43ddf8749]) (by decide+kernel)
def s11d6_71:=s11s 40 [0x1f620e30faf68b84623f04cfbfd8c6de933e6189841c51f5ed1338a47e798099f18bd8014bbbc0020e10fbd68975047c023f04cfbfd8060c5dc70a6edd421c20e7deb466a391f8c60a6005441c20e7c4a71e8c41480107124a3e30b40a7f]
set_option maxHeartbeats 0 in
theorem s11l6_71:s11L6 s11d6_71:=s11g6 (s11h 391 4794 [0x4c2537972bd4f32014493535d7ae76f8ace26c2ff9eb98acce48c4d9536d5b5369a19b4ab26b85bcfee564d357af1e29897941168964b6288a56c78b26f6bc5265ae9db139a4d685b1eda6c7ace6934cc29359cd96b09ab764fcbadfba6129b66e9e875c53f426da4f375ae9c26ee2d94d69743d853eba7748547f24c93067a6,0x5d4cecab89ba1d749a76e8b62ee9e346fab626eb39969e69dcfe683c604ff92794dd53739b4cc6551248550f12794dd559ee6682a21d570aa91cccd95471aa6ad4ca3785ac3d99b3fe48552714a853754e254ba285449bde6612f5e4fe926d4dc5159a4ea79339295f856ba777156e28de73ead683d3537d37a0f146a2998bde,0x19d1c4bddee273499294b2932d74ed8ae8dbb76e702a392133a48b54f12ad4e15e5d2cd4e6b3918bc259a9ccecb6919d2a73a8b4e67a53c71e48556389426b93626da47224865638d45326c4d9b48e4490cbc71ab7bfe4d99a1]) (by decide+kernel)
def s11d6_72:=s11s 40 [0x220bcb1d7861654404cfbc88f708b5fbc88122dbbc88fb09f5fba0c16eca30e2deff71000e3eddc8845f68a82391a83d5fba0a560948e6bdefc70c6ddefc70a6ee117e318298015107683ef4fd40099f0a7107187ef]
set_option maxHeartbeats 0 in
theorem s11l6_72:s11L6 s11d6_72:=s11g6 (s11h 291 4635 [0xc99b49a99311131012fe39315e4361780d195e4361780d4c3c5cb9726f24c3e4c3c64c384c3464c306da9858c9bccdeece83a800f9130a170d2612353083869e62684ec09930719ac34c186d3051baf4c104c0c4c081cf4c980898001169cd4cc92ff3a992fe172e4c97e897c8975096d893b0c97e8927890f9cb92fc33a16e6,0x4c804cd42f44ec1c98119f8af2132a13251334133303a8130907001301131e133213311330132f132e132d132c132b132a13530913161318383810699489940901f224d4c001a64e264c264a05e02648264635322132113201315131f1b9d31e131d131c131b3931a0698c898c098b898b0d4c544c504c4c4c484bf84b182f4d,0x133933a65a24c4461f2e4c904c844c64498709d324fe4c101a67024cb04c9c4c405c986899b8c99a034c704c4c66e49a11c99b09a08933313291312172618189a260c0e0226062680267e2630267c267a267826762674267226702656264c2e4cdc4cd84c184c6c6c698f0d31c84c8c]) (by decide+kernel)
def s11d6_73:=s11s 40 [0x878828f9f722110ea1ba8a468cdd7ee8c3130a6bc020e47c3fc417963af0ca068800f1f3ee44212741f743b7008e44216b4fcb2a20267c22d0245027d0304bf28c38d78c5ec00a6dde007e841fe200507fd]
set_option maxHeartbeats 0 in
theorem s11l6_73:s11L6 s11d6_73:=s11g6 (s11h 408 713 [0xa873e1d4098b09a99ffd726ca26c80d9d056f485a1352136319362135113613aafa6c0262a26a067e4d7c4d781a6ba26b826b631bd35a126b2174d60ea6ae26ac26aa1160162426a826a60e4e061426a426a226a0269e097c096a0978269c269a31bd34c134b134a134904be04b513481347134602d63a93753453b4d104d0c1,0x4de0ffe19d05b509bb825a89376124dd45dc9b709b50d875536213603833b126bc26b6263a262e25fe259026e824c9a18875855009b989b9097ff4bfc64dc44dc060f49ad89af09a409a19d4dbc49b7086205b1898e09ab89b69d4db04dac49b509b481e9b409ab0cf989a263626aa307f7ffa6a6ce26cc6762760e87a18a726,0xf4d8c4d844d74e4c644d644d304d1814d1443b42a88ea6fa26e4270e270c26b026f826f426f026e22696270a7537b19370138403d934a136f136b135f135c131e131810ec0aa11270624e082f42d689c081d389c0093441937f137e137d124de44c9be09bd89ae09af89a489a201e926c826cc75347137a04be183fa9bc9d0f,0x138f1305069e1c184ec09d2098389ca034e8c4e884c3a64a1e56a61a74224c1c64e804e7c4e7864e744e70431830784e6c4e680d986a61a7322730272e272c7272a27283469c98939213911390138f19add0f6ffe9bc833195e4305e03530f1b98dd38e138d138c0bd326fc26e626b420f4c9c589c50cb5d3a712271024d744f,0xd3b213b113b0193a513a41ac9c8093af13275c347d274e544eb44eb0ffe2d689d589d509bcda752260a47d264ea04e9c8fb26a61a7b535c09d813a613a51395]) (by decide+kernel)
def s11d6_74:=s11s 40 [0xa14c43fc417963af0c2ca88099f08b5fbc88fb09f5fbc88fb0c14fca30e44187d7b910892d1994623478e9807f882f2c75e1859510133ef223dc22d7ef223dc245027d3f28c38d7bfd8c5de252147df]
set_option maxHeartbeats 0 in
theorem s11l6_74:s11L6 s11d6_74:=s11g6 (s11h 327 5014 [0xf209151fa4a9bb90e0c4f244f2027604f1c4f1824553c6c9e2899f4e70ffe9a9e209e189dd09dc09da89e109d989d8029669e089e01c3f41534efc4ef831344ef44ef01a7a59d39b2d357529da8b9f4e680bc00bbc4eec4ee84c9d59de53b91a9dc095fe929d519f93a913a23e48d3b713b613b508251a7a7682766274c268a6,0xcea40f90915cfc63a007c847aa76a315460e990676726cfc47afba7ae27ac27aa17a64f244efc4ea061b327b27a824eec4ee44edc792da7a627a7a424e8043cb34e1eee787ea2a634f204ef84e9c4e844f444e7c4f1c4ef44eb466e49e8036129e309de09e789e9d609d189ce8b253ce13cd13cc1e4a7962794276827620acca,0xc5790de77529d1057809f789f7154a954c27da3a94fb04fac0bc024142c513d61d498e827d427d201f2120a93e83ffae4f9c4f984f7c044c4e884f94aa94aa51353e413e302c113d513e213e103a813df1b6e42c89f009ef89ed89ef16e9ed09ee89ee05e9b926d3db13da13b60915ffe1d38c01e155a954824c9ec89ec001e1,0x25c9fc88f541727f024fdc44ea8c9fb09fa89fa09f509f109ec8d9f93f313e013de13b70aa71927641e9727ae674fc84fa44f844f605c8c6e13ef13e713dd127e2727e024fb84f984f705]) (by decide+kernel)
def s11d6_75:=s11s 40 [0x48906084fa09d505447f882f2c75e18598094f88116c74122a8813ec6c182d7856b034ca29f109d149b3e31d2a204db5fe13e11681228182510a4c3e144749ff84442cc784891c0c14bfc27c22d02449b04fa7058fe2146f]
set_option maxHeartbeats 0 in
theorem s11l6_75:s11L6 s11d6_75:=s11g6 (s11h 310 2523 [0x8ca040a03819e9976cb94041933ea028a0103a500c3d2c61d772cea009c9361d0cf3d72500c5018e4a028cc7a58dcca0209403124d94021401140017bd3de13b9136113211724ff84e869ff895f4ff84ff44134ee04c8068d2651527f8353fb1377bd727f0327f227ec24fdc3d501d8269fa9cd364dc93f713fa397bd330b526,0x505c4c13509c50985094f7a848327742646350ba0ab41941d14181410140c140f140d1423142213284235416142013df141f1057c728380c6a0f0a0e8bde9283826506c50684a0c88640a0c0346fd940b12505c505846fd3282a2f7a5050504c503c6a50284ca040a09097237ea088a080ca078a070ca068a060a058a050a04,0x349928ca1b013650bc4d4de4e4dcea1a8a1a0930a172866286437ff4de450c450c050bc4fd04a11834cbde9942e127c0277626c6264821e4156a10ca15f8ca0d9ef5044503849940914281422142d1421141e1412141a10c91427068dfa4a160a15893284c2f7a65080505450a850a450a]) (by decide+kernel)
def s11d6_76:=s11s 40 [0xe0f0e8511c27fe0be8022d38340214a26c4fcb2024fa244013e8d1e6904f893a343ba878e820a8136bf1794f0888599f08b409109f41e69441dd4fcb2024fa24401828e06093aa342a281f2bf1794f0888595f0c108b7f]
set_option maxHeartbeats 0 in
theorem s11l6_76:s11L6 s11d6_76:=s11g6 (s11h 383 4874 [0xa228a220941f13fc1ac55b83a4e9337570b320d41f01161bc07c80560944312ba8842d74ea208a200350fc50f850f4e4f946d751e0227ca26503543c059637fa87642ca55b0b8607c881151b6a8740d3335924f881d32cea19890d439141e13e1132717bd41e1274228647373fc943514311438069930a1a0a180c350dcffe2d,0xbf0a2599d73ea290a1089f489960bde9421137d144a3986a289cfa65628982892773ea280a278db530f3fff3e932a144e144d09db14483ff9cfb3a89824c3c6e6512c512864d39a6512451205c9f3893b73251146d4411440398dfa4cc364350804f984ca4508049d18a1f9ca220a1f1c3511c681ec37288c3736a1e89a0788c,0xf6e7d3ee1333126d628a87373ea308a300a2f83568c945e145d145c06b31993650749d99ab827a13ed105e028b670b5a266428b627022e7d44f128b472516449458128ae24ea2b0a2a8a2a09c09ffcf021352662727d827d026c8266205701ffe7d39a105e027d67270228a62660728a6289a7ffe5cf85840586264fa84cb449,0xbd72517c51a06b28ce28c221ab466b25198517c03d84a300a238dc59e9464146319372517051946b28c828bc3261acc66b2518c517003c44a2e8a230ca311c9f7899a0b9936f14551b49b9]) (by decide+kernel)
def s11d6_77:=s11s 40 [0x1103c51c88356873a0590121a8a1a7845a7da2fd208b1274686e50cdd0395025d7e2f29e0859869e116cf97e9441b94fcb202439f20913f74fb812279e8d0dba070afc5e53c20b2a21cfabe12211683cf28836e9ff84f848a27f]
set_option maxHeartbeats 0 in
theorem s11l6_77:s11L6 s11d6_77:=s11g6 (s11h 410 5222 [0xd3698749c74cba9342aa06a3c096733149d8033b128ee24a3b0993a8ea28e814aad5d616bcce52af264aa39830897fd4723ae52aecce4ec0947114701bca3799d337344962a173a8d60d337728dc265ca2ca2a5546c146a3999f51b4e4cfa8da33eb38d46c0ccb2658159aca358a350dffcee5352c6566a34899763a5b2e1d67,0x2b552041a900267ccb56f3ffd7267cabc0abd074c4f2a5ca8e9551ec1a67d47f147e1fc93ea97aaed47d147c0ea551e831959b51f467d9f51f459c6a3e05e5aac2b7328f628f472baa62584abf3409d32552a1a8ea773f49992e6499728328ab551e451d0e57e6853aa4a354351c46f9fa4cca370b94394522a8f028e0728f20,0x7c2a90a0d3267ca154c54ee7148c148b0fc552103115226552754cfa914291229062902244d2a50acf8e99291029040d30d48b390051d274da68512136ac5790a4503521c6874e252aa448a440a43873aa67cf4a52186a90a290817a6e42da0b92a528949c540552a539d7ffee2a55f03230ffd15e413aaa418a410d39d54801,0x51fc51f851b85c56574ba9eb270aaed491172e499947d15ea4883a5240523c52385234772b44b2ed24ba9f4a92aaeefb51f451b42d2be5e4a6ef24c29fca932a66281530567d264]) (by decide+kernel)
def s11d6_78:=s11s 40 [0x10dd08cc4451a2035fbf7188297efdc010888e4fc127d12204188008a8ca23854707e886e1a4a92a34e111f824fa24407f1b16394fb8362c768e0d892fa344663628d1fca364188290010d88e5f8789f]
set_option maxHeartbeats 0 in
theorem s11l6_78:s11L6 s11d6_78:=s11g6 (s11h 346 5266 [0xe5b34c9cb7617112e5963a59f06ca46965a79ecdb15da61d275cbaddbe779b691195d15ecc84a57137e43ae29faf36ddcdd6b35dd4d7257615ae9f84e6ee36e6f1ea6eac676ef3159a64cc9f9b6c7e76c7b4ee936716c5adfa34f5d8a8f5cc1edf45636ddd64a59e48e52555134a512982a862a1aa3a2b0425600b5411d2d2e1,0x315b52c9aea6eaddd7ca4cac8d793233c3a4fcda4d8f1ada353b7f716dbb478f7669bf71c9c78d3d6d4c2cefd43c8599e76e2b68f57307b7a2b58db1b7ed14d27dc31690880ec2993484019bdedadda935c95f4dee1d27e6d76ddbd18a61d275cbad774aec2b5d3f0a6d269bc7bdb36d1ee1d27e6db1fda79909]) (by decide+kernel)
def s11d6_79:=s11s 40 [0x4cf8c5ec00a6dde00081be7deb48728466011f8267dfec03062ee38506f9f76d1e88e47e3182980183b406f9f3d7ae093e890a2365f8c5b8a5fbf7002fe8e0bfa9aa349562fe9f9a9a7deb824fa04284222d91c1112777f]
set_option maxHeartbeats 0 in
theorem s11l6_79:s11L6 s11d6_79:=s11g6 (s11h 276 5315 [0x537c1a9ca36ceec3a4eb875d6bba9c836929c62eb2d74fca710d49b37a9c2754e03ade537c1d76a6b8a6a8a690a670a6582bb53585350534453345da9b464d0ca9a02992299024e669324ca6c8a678dd95b2192aca6f0a6e8cca6c0d31742f5594dc14db3dd4da14d914d814c7167c3a4fcdaea29b7f7535c5358534c4522db7,0x1bd4f63aa7b89aa7b1d37a0f53d44b25a66f493da9f29e45bea7a09fe53cc4fb54f11729de29e429de29e26bd253c04fcda6a9da478f94ef1ff54d002a4ca77100ab29da404a94e414e03874a750a730a728a711cb96bfccb3a9d8721543329d672150326ab74c3aef29d424a718bbd57653a4d753a0776daa739d4dd539877e,0x6ea7d8a7c08a54e6166ba269aa7e094fb382c914df26646574a9f4754f914f6124f54e7126cb5d3a53e06a6d4ee1]) (by decide+kernel)
def s11d6_80:=s11s 40 [0x520022c11c9f964f94578c4007a68f6a14dc7e6ee593e8761ec40620a40046ee391d11c2042a6c4f88e902853127e08633ee829d81f63037cfaf698f4623f04cfbfd8c6de90a67dd18626141be7d7b4672291f803c1be7df]
set_option maxHeartbeats 0 in
theorem s11l6_80:s11L6 s11d6_80:=s11g6 (s11h 261 5317 [0x33154ec14dd394dc38c5d126541c42a030154eb14db15061299272a0a32a0c2ce900782c9643f7baa0a0e93f36bb6eddbaa082ea9d429907cd50214f414f31aa808a818dcd53fc4a820994e3053564c7d950313b28fa9fc37bdff354fd1502150114fc0dd29fc6baa00276eb6eed53fc3753f853f453f0653e453dc53d453a41,0xa24cb95120bd2a2e26e4a8b0d5ef54502f441d0995161bf720e04e9aa8a8c1fd20e46545066a64cb9337d65ca898a891c9b5d6aa222a203724ca880a868a8609950f150e19735732a1626f72a1a724c982f20bd32a182a162a122a142a120708169685c431088619d99796e312d0d9454202100bd3d3333c94de38ad912642a8,0xd3d51d1a19e9b9ba1e3a65470546c5468546054641f2a3018e]) (by decide+kernel)
def s11d6_81:=s11s 40 [0x2cc04cf9461c6bc62f600536ef003f4217ea3437ac8283ae8c7e4007d51f9660267ca30e35eff601b70a56094b5e31b714bd8e22563c1cfd85a10a869c2a393f2c9f28af14800d55384c29d8fcb04b27d4e43db81608c7f]
set_option maxHeartbeats 0 in
theorem s11l6_81:s11L6 s11d6_81:=s11g6 (s11h 250 2803 [0x998a948d542454c8549c4bb92a4c72a4a2a642e08b454c454c054bc54b854b4654b054ac54a8549454a451edaa5026aa4e2a4c2a4a2e4cd1e3a66c6cc9b54904c86a91099264d1d326427ce5490e548c42801a4c9b1d7266f59522172a427337a972a4032a3e21aa3c2a381daa26547c5474546c64bb869aa8d0c97767e54781,0x245faa91858a0a8c922aaa2a06182a147a8aaa28aa2025b825f0aa1825e0aa10aa08a9f825b8a9d825e09bb9d0b242f4dd85ac2a7a2a722a802a7e37753aa7c096e2a7a07f433f0b6d1347383d53c1b950c151b13773aa9d8ca9d025e0a9c8a9b09531074cc95301e7c3a64a958a9c0d54d054dc54a84ca9b0a9a9ca8c0a9a0a,0x2a6c2a920e99524151c154b154a1548074c95471bba95341546132a922a902a8e2a8c]) (by decide+kernel)
def s11d6_82:=s11s 40 [0x7056d9151c15b2f9468f5c56d1a3a14288d9062fdfd8a5fbfb0042b6391f8228c1c53cb30133e51870635f8342199d385c623f2cc04cf9461c6bdfec636f49810ecf9862614d7bed083734643148fe82801ed07df]
set_option maxHeartbeats 0 in
theorem s11l6_82:s11L6 s11d6_82:=s11g6 (s11h 243 5434 [0xaaa8bb556c5c9336bb32aaa3bb07a4aad0daab22ab07599b555c5558e87aaaa2aa62aa836aa99da7867a55481d30e7a6e3929324c926dd9833d367e62f4caa506248850892a9624cd4c73453659bcd551172a9e26b2aa026aa9a332aa2264d553064aa81caa709a19e9954f1954e1aaa68aa60995423b550054f066550454f81,0x12ced6e9927e5d6edf3aac636ba92aca2ac82abc2aae24f37e5ae9faab08dbba7aac62ac22ab436bddfb96ba7e87aac23bb66f5588ef61eab08aaf9caaa09b55804aec9f5f3aaac36d8fcedaabe7695591dfdeb976bb55786dbdfa5e999b49e6eaae8caae1d5554e46e9e]) (by decide+kernel)
def s11d6_83:=s11s 40 [0x365f8c5b8a5fbf7009c4e4428d422910a34a364428e25444850887db27118420a1eb90fa7108fc62dc52fdfb8021f422440851062fc523fb009c3e4a68d421929a42086918c94d3874112204e1b215be197f]
set_option maxHeartbeats 0 in
theorem s11l6_83:s11L6 s11d6_83:=s11g6 (s11h 354 5478 [0x5bb71a7b690aea5d483ddf8a7dc3a4fcda4d8f4d6b765de1a7b69859dfacdaec1ecc936d1ea4ccde87f0f0c5a23b0a64d165c95f6f469ed8eb97526bbb36bb07b0f526dbdb219dbb52be99358749f875d6edd26f469e98749d72eb5dfb96ba7e87a6d269bc7bd87a1b76f70e93f26a8fe89ecdbb5b2fb659f2d97ef5c95f5cbb,0xeed0ae164b3a64d56ecdd2f5c9e36d215d499b5d99b1e878bba4d6fa9307b14faefcb5f1d30d3db4c3a4eb875d6bba7f243cc36fa5eba1eb5d3bbb07b68de3d61d70f43dbc972d7d2e5da5dcbb5c3c2ccb87858749f97]) (by decide+kernel)
def s11d6_84:=s11s 40 [0x71a8042a6c17b4e330742f69c621885ed38bc71687e30536ed8c3130bd8a3ebda4412fc00a5dde0017b087deb508e87ae3f801cdbc217b5ebdc80c414801071eca32386491f980a257f158e291f94578c4148008c0472111110947f]
set_option maxHeartbeats 0 in
theorem s11l6_84:s11L6 s11d6_84:=s11g6 (s11h 321 5509 [0x89e97145cdee67a6a52cab987239eba1eb5d3bba6d1bfa83f93537d37a5c1f125b37b99edbe2138f2d1997ad7894d0fb5e95d93ebad7b62ef1e5e9833d30e8474c8474ca27d34cfab98b4b3d6749b44d34793370e7a610cf5cfa898f0cbd324d1e5ef1d0b268e985930b7327ad30b3583d0a165b30b730eb96bfef4b99671e16,0x2f5c85dcb59a04ae4d14996f2594be93cf49d935e4f24c52453c9d95125eb90a69e49853c9d95123a6429a792661d27e6d76dda1359a4c1f1d31e9532947e2c8d9b0e43e9da3e336f449637f934a619e84a69e6eb5d3b75b776a79bac26a44a688e7a499393f29e574c]) (by decide+kernel)
def s11d6_85:=s11s 40 [0x1087259f43f443d2fdfec00e6dda151a0d02950ced04a508557efddefc70c5dddfe10e147cec2957f09a053d64d4fbef53d5fbef64b1c8e88e102153623a4c49f8c14dbba30c4cd78014dbba08be801cdbc217d4f7a23817b7f]
set_option maxHeartbeats 0 in
theorem s11l6_85:s11L6 s11d6_85:=s11g6 (s11h 255 5482 [0x6e3d5b2395ae00d1176ada99d5b115b015af00d012b682b66379995b23935256c451fc3a6a4ad80dc78e9874ad783a64c95ae39b6c7f24ad70b875d8ebb01385cbb4ad685e805013725d8e7a010856b07cf41f57e31db83eafdacdcbdfc67aea45cde19e8bf55ac15ab2df2cf4ad5896bd0fb90b55aa126565056a455b055d01,0xb95cb1947f369accae28d1ecae919d27d5d115bb386ae809f573c6a6cbd0c695ce3b5734e5730572c6892ae51af6e51eae48365720d7ab8e2b8c47c3900fc5c3a571457108f8b3c95c312b8472b822b8026e34d36ad2b38b708bc56ec56fc56f856f456f0ceadd5bb126e3d5ba06dc78d3d95b935eadc0adb811789b1eadb03,0x6ae0]) (by decide+kernel)
def s11d6_86:=s11s 40 [0xa542154fc62ee38537614644a9ef1ca3df8e4068a067a054afcb23df04889152344409c6ebf3d547be3928a86887e8a82887a95904f504ed0a24a4388d97efdc020e45c5f966025423d560e48e5f]
set_option maxHeartbeats 0 in
theorem s11l6_86:s11L6 s11d6_86:=s11g6 (s11h 368 618 [0xd632bd4265caf0095e923d52a06ea392570c57a01d355e715e615e515e415e315e22df5784578056ec7129db52eb056ac566854a44b48577c577849a9fd7abba2bb82bb620f57684ba1948add8f02abb2479f460d3895c357606abae6bd5d615d506e715b615d215bd12ba8722bb4d7a56f05cae09d8d5d3392ba02b98324fe1,0x35eae00af20aec08cf8152e12d3386eb0d256d7f72c042bfe72c026bd5c9160015ff1952d3a3d52835eaff09818afe8afe0995f9130115fb15c415fa13abf22bf02657dc4a960dc7abec676d5f535eafa0af987d00add09b2f43495ce15f20df9727715552b15f135e92be047abde27578466abdc6bd5c715ed15ec0289147ab,0x5840581ce4c9d2bec229f36bfb119856f0576c584c58484fd388aa98096a07d287d0853e1bb0345473d6bd5cd161139610172711a02840583cd7a4b0711eb0689d36b06013d0a3d60b35eb050cb048997258208f3e90581ce495c216063b5e8263580057f04ecae08af289952f16743581458104827af58084afd09996030466,0x2a642ed2c342c303261e72b8c39958644d56d06e3cbd30caf2182f01a987892c302e4da5ca3d6173961616153920997ace95d3b2b7a2bb82654c44da18a4b0a1af]) (by decide+kernel)
def s11d6_87:=s11s 40 [0x266d131a30295825239830bba4c08766dfacc376fd6985300106158f9bb04cf9461c6ec631fcc00e6ec29504a57efdc60a4fe927df7985fbef4cbf7ee00873e4052a094851a0d8520d4bf04cfbfd801c44a7f7]
set_option maxHeartbeats 0 in
theorem s11l6_87:s11L6 s11d6_87:=s11g6 (s11h 252 559 [0xb1b0de758c458a458746658d464de56e458d058c058cc1a49d632163106c3147d5b81ab18093562f1258b8658b458a058b058ac1ac54258a40b5c6ab6e258a0589c5898496251356240696231b588858844b100b0f89f684d21ac3c36d58740bac8f0a986ddd5b61b1ab6a721f32c320dfc72ee2bb409acb7d61c13fcb0d89f1,0x18d592461ac962c942c922c582c5624d59085924589c4b5fa59206ac8e2c8c2591459104ff2c8627d6421df963c16371634162d161e16411b1ac502c602c4624db5640163f163e163d16bf1ac582c4e26da9f486b1e0b1d8b1b0b1d0b1c8de758cc58acea78d63512c4a2589866a7c1562e132c5e2c6c054c2c442c70346b1b8,0x59402b245934592c58f059486d65105f4f59406c6b2783e593859206c6cb3ac982c942c6c2c8e72c7617a6d26e71ad7eb9a359345930592458cc5cb2]) (by decide+kernel)
def s11d6_88:=s11s 40 [0x13027e51871814ac1296053b03ed846ecc0db9660265d131a36efe600736e14a825231014e81f643b027e093e89152344408510e2fe90a4fb4fbcc0a5fb4fbd32fdfb805f8e5dbe2fc70a2c7db]
set_option maxHeartbeats 0 in
theorem s11l6_88:s11L6 s11d6_88:=s11g6 (s11h 265 5715 [0x66365242789cb0acb1e6a27d734e426de3c9f854e0a78c433d32611a78b474c29853c699e4a692cef6ca6735c8dd07a4dc98a6133364e4e505650947c2d81a25245271a629bcd47ea6d14d19b1be9acbcdac24e5b9237d704da693667c6ff0b4629656bad0a9449e316d14b43791dc3fabe49b49a26eb0a944d66d7ec93a423e,0x674d0a5b0e54b76ab74b9b1ae9cb63661f4ccb756c656709f6cb85b7598d172bafd773f92e95a76252ec9b3631f2e9ce2b2e1534da93fc36ddcbd95f567e4d34b361e29a6198f2142c3e5a65b76e57a8cd]) (by decide+kernel)
def s11d6_89:=s11s 40 [0x252593e1fe3f12940af0ed1fb6578027bf2ca12904cfa24688510e17eff60072ee25214a81cf7a9f824f9c578021540a1010a110c7efbc4a4855014abf0a15b842aed10c727e093e891a2144948711b2053a07dafc72dc00c7b]
set_option maxHeartbeats 0 in
theorem s11l6_89:s11L6 s11d6_89:=s11g6 (s11h 258 2764 [0x833b968a168916881332d0e358ad513a4cdd5c2cc8b431c9b60b7864938e99752685542d0a265a1064dccb418973276da92d042d0226f2cfe2d003601f8995c31a973264ae109352e61b2759fc4a3f96371853b20f4b85751bceb3609b00f459b859f967e0bd3379d67d167c392659ece6cebb82321a976758d859e859e443de,0x2f4da74359c45a54401f8b99694137b92e49d9bc34d5a4c64bb8692d30337803f132d2e2d2c2d2a2d282d262d24772d20772ce22d222ee5a446c6b3703e592059b04d8d62e16231626132d202c9072d1e2c463568e19803f395c4172e4b468968638ad719685168d12d182d162d0e342e0196]) (by decide+kernel)
def s11d6_90:=s11s 40 [0x1fa117ef00286f790538fd7e37ab7dcbbe3d1c9f824faa494af0014a9f074095a1f9660267dfec00e6dda151a0c2953f748eace3b0a557c7256a7e593e515e00ced02fc0919f97f8f5f785299da7ea7e9f0bf5b891aedf0c9fe8e2ff7f]
set_option maxHeartbeats 0 in
theorem s11l6_90:s11L6 s11d6_90:=s11g6 (s11h 356 5416 [0x5e037a1955868572466e1aed6a239274afe486bde96a31ab508b4c0b53090d6a5183d6a43ab50099274aecb519aed6d75869326c75c99bd65a885a84649ab501cc34b4f09ab4d8b4c8b410b4f9cc35a7465a705a685a001d32d3c2d3a264de57201d30e993795c7074d2f5c992d38736d8f1d32d362d34264de09ad32328fe1,0x2b6c6d2642fd2d600e996ae18ada3b9352d74772d72325ae049b4b5b8b461cd5ad85ad465ad05acc0fead6424cb588b5783a5ac464cc9d99a8ad83827a16b0172d5e274da0b84685122d5c7266d33596ab12e5ab45a44e5ab05aac5aa859f964816a916a806b118d8d007e37c803f16a8193b24fe57286f86b53836c03f0af21,0xb648b640b638b630b3a8b1f0b6291eb62050900cd83780aec8cd4aed1de5b0c5b085b045b005afc59c858e45910587cd7ad6672d105bace43bac7247ebd6be16bd16bc1674163d16bb02eb19b874dcb9970d5ce1352e65d9d2b9a24d4b99b5fc96b91a1c543e0]) (by decide+kernel)
def s11d6_91:=s11s 40 [0x4e6146de531fcce001c7c70013a58dbbfa84611cb1836efeaa17701418f001e67ec27a408349c9f854b6efae599f7d77f704cfa262a6346206dca32530e280361c7ddb800961fc7047d]
set_option maxHeartbeats 0 in
theorem s11l6_91:s11L6 s11d6_91:=s11g6 (s11h 464 1776 [0xdb12c702c762591858845c87c87bf856f050984ac8ae42e7019c126d6ba764b108b1c0df56461ab1d8aed0b6d0b6c8b6c0b6b8b6b092cec2c7e2d8a2d763786b6a89638163b1adf56d416d316d216d116d016cf16ce16cd16cc1673163a16451620122eb5a0b528b490b449adaace66eeab1d050903b000cd87eb1d5b2c5b281,0xda20f963c16e316d016c316f816e216c216f706b7b0b788b758b708b678de5ac41adea2de8356e016ce1b5ba86ade62dbe2d282d822de42de22dbc2d802cfcb78035bbc5b745b346f3b56af16ee16ed16ec396eb16ea16dc16cc07cb748b6d8b498b5f8b740b738b73035b945b905b8c5b885b845b805b7c59d6de16dd16dc16,0xd61e3964016d816c816be16fc1b1ae0247ae002d6a737996b206dadfe2dfc47adf6379696125a5c65ba05b505878ceb790b7709b5a545b9c5b5c5b1c5af456f85d22bb82dfa0db1adcc2da66bd641161e16fc16fb06b778b768dadf42df22dca2dac2daa5bd659163c16d216c616c402ed16bc154833a0e062bb626ebf5b90ea,0x96c58f8587c5c08067c5c605c5c1c1c5c585c545c085120cf83838aef8a655e31ab8a0b89833ca45c48587c1ae222e2015be2e1e2e1c2c402e1a2e182e162e145beb848b840b3a0b390b838b830b828b2d0b1e8b100b8109f1c185c105c0c5c084f8e0c2bbc36d5788cecb6c8b649af6d61e06b7c0962416b6192795c272bba0,0x8b9c0b1c0b108d5cdc5cd85cd45cd05ccc5cc85cc45cc05cbc5cb85cb45cb05cac5ca80feb948b940b3b0b1c0b8d8b8d0b8a8b8a0b870b838b830b8189a41a016761ab1f8af18b938b93035aa45a384f2b0d8ae789b6ac420d725163f171917051b6ae482e462e442e422e402e3e2e3c27f5c745c7059d459cc5c6c5c685c645,0xba78ba28d5bcc5ca85c285cfc5d381ac462e9a2e982e522e3a2e122bc22d7e3588c5d2c6a7c6ba50ba48974817471b5bcc5d185d145d105d0c6ae502e4c27d5341315171c1708070815e01aba10b9f0ba08ba00b9f8b9f0ad60acd8a998a79898a096c0b242e5173d06b9e0b9d8b9d0b9c]) (by decide+kernel)
def s11d6_92:=s11s 40 [0x3842be839a9f8267ce366edfbe240f94fe830f337619e98106c9cddbe99660266d1376a98fe6d000e3e38009d2c6edfe42308e58c1bb7f950dd868b033d83c2dbd063eb9e65867a6041801c7f7]
set_option maxHeartbeats 0 in
theorem s11l6_92:s11L6 s11d6_92:=s11g6 (s11h 416 5918 [0xebb08bb009fed7eba50ba08d5d7cd7eba48baf0d5d745d005ccc5c903f173aeb82eb62eb425d20ceb990b988972309cdbe9ca9f8a35d605d3c4ba60ba38debf5d645cc05cb85c943114e055c88199fcc9c8d9603420e12272bafd72f17211758172d0a4aeae0d4caeac2eaa2ea82e8c2e580b6d1aea62a95d485cac5d445d401,0x553d5378da5ce97820aa55dd85d886f2f022f002efe2efc2efa2ef827f5dec5de85de43894e655de05ddc5dd82994ab537157600a1517751774177317600f820a153876f2df5dc86f38cfe2ee21b8b9f977002e8176f176e0db55db45db05dac5da85da45da0b7d767176617650e3539d5764176317620a752b14db55d804fdb,0x8bc28bc189f5de45d94cebd00bcf9cbcf0bcd092f3a2f382f362f3424f5ac58a98d096d07c005710b3af322f302f2e2f2c1caa6d2f2f2a2f282f262f2425e445e404bc78978e178d178c178b178a1789178803faf0e2f0c2f0a1c2a72aaef02eee2ee62ee42edc2ec82ec62ec21f08142c1c2bc552af082f067692454f83104,0x578a176a17b417b317b217b13ac920a9789178417821ea54c705df45dd05dc05da44adf53952f606bfe5eb45e80435e745e205df05da056f95c619cabd79cbcf872299aabd70b5faf382f0e2ef62ece1f0272f5a2f36379cd855eb0cebd58bd50bc30bbd0bb306c2af5224ff6bf5ea01af4e36bd30bd28d6f2bd20bd18bd10bd,0x832e65d0c454aa1f26ea9b2aee5ef42f4cbe08bdf8c35f005efc6f2b97be06cc1a9c2a435ef46dade57bc07cde5eec5c97a606bc88bc819d781176d2df6f5fa5e9438156bf5e3c5e385e005db03e14e5ed05eac5e345dac6f3b095ee85ee45ee05ecc5e905e305dfc6f67e5ec8692bd50bdb8bc58bdb0bda8bbf0bd88bd19cde,0x6ae8]) (by decide+kernel)
def s11d6_93:=s11s 40 [0x42e83829f8265da206ddfdec40e14447437b5f8ddadccf53f0d16067b5e598099f54c4051af7415ac0d328cfba1c8e0e218b28809b4fc133e5253761729f7ee192837e9f868b033daf2ca38099fe09faa6203bce0e287dd8afbf]
set_option maxHeartbeats 0 in
theorem s11l6_93:s11L6 s11d6_93:=s11g6 (s11h 259 6082 [0x556993269d56b493a6a01105caea910b4eaa6440bc8ad57152765b7842f039e151b347894e2546158e7c2c902a6f98eb9230a9d326f3c4a31485af0aa4316da28aaa60a2478548256629b588356e39b4de549a609f0ccdf559a7ea26faa9ea87cc702acdac2702b56699bb96b5b29aa412d1aa98f885853599854e9369ddd851,0x8f2cd2f3c0aefaae55d6e676466932f4c22b4f9e15e119b2cf255c27c31cef28b78f05118b70ae66e1d30ae45ec9bcf6ab63ad7b30d26cdcd599daa3e69f08cdb8e25e1599d8ad36b0b5a6c472a7649fcf5ab70e2623ee898d378eb557]) (by decide+kernel)
def s11d6_94:=s11s 40 [0x3c19b60a9b3efb7b99f7dbccc18960908267c66d054d7efef32090a7e152db9667df5dfdc12263a0b16086a267dc0e470710e3a2404ba7e89536efec335060d3f68446c74112c2cc04afb444bb8ee48e342177f]
set_option maxHeartbeats 0 in
theorem s11l6_94:s11L6 s11d6_94:=s11g6 (s11h 274 6050 [0x76abfd8bfd0c5e9875ca9aaf5824cbfc8ca2aff072a6abfb897f617f5397f40af217f31bcca29f0e32aa997e833a4bf91c34de5fc43a15304f432eabd40bf51cbf7056ab24ec93cae6399851afdc2f4e2fd214d7ed003d17f011155fbc39afd82fdc715ca9eaf32fda2fd832a8a9343e82b942f4c3ae4999955fac5fa85fa41e,0xb32795d230067320ac228ca9560186d3fac029af45769cc020c5768c0189377ccdc3a1d980217260cf4bfe8b5fb727ace5741cc8aa4debf4f6c75af44546bd68bfd888aafde3002300037274aa928e1c324bcbff8bff0532aff82ff02fee15d82fe82ffa70f95255fc05fe862ad53b24fe64d51151afec222bcbfa8bfe1c562a,0x1115611593b24f2bb4e09ac6601c4999115e1d3222a980c180d1b99801180c122ba8601463d580b180a0a8560184b8a856601866602460206d845677b3000152ac038c030b5f]) (by decide+kernel)
def s11d6_95:=s11s 40 [0x54c68a0081829027ac13b61464a61c5006cc6fd7f918debfa8a62a3b12c5430217afeb798266be803ccfd849c9f8267c62f600536ef000463660a1bd54744b120011050e87b6821639390c3e781ee8e7f]
set_option maxHeartbeats 0 in
theorem s11l6_95:s11L6 s11d6_95:=s11g6 (s11h 394 5653 [0x4c60446fe046804415fc2fe1982235cdc577608456fd37b040303e303c116401180fdc75303a1b0bcc0e0cc0d8c0d0eec0c96ec0c0c0b9d6058eb02a05ee15ec302804d80e9813126eea0f65d4e2a6048eb022302004d81164160826f5b5d7ce4f2f4cb0b8baf09e19e8699274c9a9301e301c72401f8cc9e975d3826c9970a6,0xfdc16fa305816f6011a011800de753260ac5d60a87759e42bd460a4022001bc4dd60a059680bd8b70bf8ed8201815112b0b82181009c90093112a0b8100921766c2b04e304c1b8ac12891290b8018121a9c5024437608c606c44082bdc12bc271c022c607844042bd0e0224607c43f70c120d2720608c6078607c5d805c0860,0x309630943092307e30902cb6303e308e308c308a308875dd61f163d07ee111f0dd843184218411840183f163d0379183e3ac1e8c1e0b221db076302630721b8bd60e8ed8392d2560e0604460dc60d860d460d060cc60c837b0622cb606f22cf4072a2cf42cb62c8a2c40747ef08b213060305e7305c3305a0fdc3bb0525bb052,0x61904dee5f9f4c318c2b820c0c311d60e461506184618097e970903f5185f3ac2f0afb07230ba30b830b630b42e1007941bf615861640eecf76160615c61586100612059e459c8e4cc2a9cc2a11eb391d59e4b7614c614861446140613c613860fc610059e86078440460a4edbac882ce87bb09a3090307e2ce8072a2c3e3098,0xcfd8791878176604c218773ac3b1afb07230ea30e830e630e430e22eca098273f61c061b061bc130061b861b461b061006120596858e44986b0dd86a186918683986718663ab2d11eb1c8eecc5d2f76194]) (by decide+kernel)
def s11d6_96:=s11s 40 [0x1e00a0c7bef7e00f33f613d2041a4e2fcb30133ec9b748c18dd8a3dd800087cf4127512204288d91e068b033d83c2be80a0c78fba00f31d5867a60418063a9cc0a96f4b31f74118028447fd]
set_option maxHeartbeats 0 in
theorem s11l6_96:s11L6 s11d6_96:=s11g6 (s11h 388 6266 [0x1d993915ad6b39d4e5cc49c123d6926a4577647abab2936727246d4aeea494de7932126653c989552c65ccb097b312523560d694d59d51534311292fcad7025ccd79662ed348dc56ae3b32530e4ddb4fbb698728e2a3aae429bc57d142fe4948afabe52caf97928b2b82a2621326d4a2045394bba6e5d9f43f3130c1ec292b2b,0xd597b1573e331e53b3af26fc27565ec55c3969310aa57513e13ae627934c9eaef182dbc60b27accab4529bfbda2ebed696b2fd6413edec99937d4fa64a4a4d59379d3ef3a6aca68aca29bd2099e9eaeea4de917896a68a4d59bb3d3b33a69cce9ab29a2b28ba6754900a8959c25ba5ccc9e94f2c267cd694d5595544a8e3287b,0xb455a0ccc2d3024945b9081a09a4744e2003709251e177d70e844dc3a482b086641696120a832d0b4a152537896675619601bd8b2d2423544b20a355ad2617e823d0502f456b2bf812c42717b9db0c508ed7a3596384b0bd378ac2fd0afe3abbb130a56cbdaa8670e5ee54cf8cc7b4939933cfc26233852f6ada91a1312aa119,0xa6f0272126e527dcde6a5215ffd419a85a706f333d10ca0e3150f4c32e3abfc9496861596e549253125caa25817082eaecbf43340ac969a126a624]) (by decide+kernel)
def s11d6_97:=s11s 40 [0x53d07d51725641e15fbc01418f7defc01e67ec27a408349c9f9650004cf8a46ff18bd8414db88ea0a7a7e11727700799fb09393f04cf8c5ec00a6ddb042396f4c6d3efaa8cae9fb01ef63c601d6cf9a2a0ca804301e17f]
set_option maxHeartbeats 0 in
theorem s11l6_97:s11L6 s11d6_97:=s11g6 (s11h 359 1254 [0x319c0d021e54303031ae77ac6b098d10df3d28d081e58302831aa6bb1a8726b7b1a63bb1a636b898c690c689d1cf4cc681dfff4cc678c67098be18ba0deb2507b7cbd632457630c1d307ab7b16a27b16a72e222d962cc7133c2b02c225a170a75be562f462e462cc5d2c0e8c668c640c25bbac650cc620dd6652c0e08bb7cbd1,0xadf56388ef303c220615f80fd637d6384607c1fbc636ceb58e018df183db910e4750db13cb044268e31bc2e1d31ba107c7537714cb1b83042170c31b677b63586f958cb06870f2e18a117698da18d518cf18391bffb1a83318c31221bb1b02ff1a0c63643cb4620c66f38d042cf237ea98d3067958b2d0e6ab1b031a4237b1a0,0xd444b85c3670df2b1622379763c0489905c903aef58e118d618b1182011310b9107f009c918ef18ee18ed17ca69e751300b9018df1944b1d82eeb1d62a86319ea25e171e304c2a963a86663746eb2ee833944142c0043eb1d231ce31d031b0349608c44102bfc1fb0271c639c286c4c730c728c720ae58e33ad22cc2c14cf95a,0x331f431d431f2143a358f83ac7b8c7b057c8c7199e2b6c7a9d63d063cc7b558e211350b95181018b9bfaaa109a58883858184ae8f2ab26f431bc71baf762c86f3d662c844d02e5043eb02075bcb1c22e2c2a8229f2269425ca31e431e21744cc441844b83e202e4c2c082e1c287025701b3c79973d5638054e856f1fb463701d,0x2a86319eaa88269a331f4]) (by decide+kernel)
def s11d6_98:=s11s 40 [0x28c94c38a00d98efaff231bd7f514c6896343b047583eec14f60fab7afeab9919959401e37a1a2819e8152bf2c8f7c12224548d110209ea09da144948711b2344a343a08e9041f77f]
set_option maxHeartbeats 0 in
theorem s11l6_98:s11L6 s11d6_98:=s11g6 (s11h 451 6380 [0x759111910190f0b123a45a05850c8702cb04570c868dc990c3ac6f1d17642cea5ee6f2ec850cdefde955351199909190818ee030c19073a3a61cf80c0ce4c8303938c828c821d640c0c28ef4ca9a8039e81810c81030889871f19011b932007522e6f4c6f2edd63c0663fc63f863f4e9d534e04b7134f3ac7e0cc7e0cc7d9d16,0x12bc45d91d3a91bb2283220748a9ab845c858783a001889c95f8dd7b8966095e75bad38a57a55fc9535612e708b808b608a10f8a0b0e0b0c0afa0a1e191c191b0b8e7e0da20620035625c9fb1f200b81142323432322e15e85fe259091bc8b70b0d0bb230324c6fd645c645812c506454e8e9991408b50b0b39116032263224,0x3f70662b27a327832763274011a0118327217141710327011640fbe326e326c326a326832663b8fbe32641bd931193000880afd192f192e0dec9683b083f7939a9e822f0bd64b064acb764a837b252325005fc05f8324e324c524a35207eb8eaaf4b9bd2ee45d9253a9332483246324432421bd759200ba6647c647822e82c4,0xc41bc3792cd5abd48b207ef19611960195f195e195d195c2af577656c37b2b432b2550a8b9bfbb62b2b06faacab86f2fd655865546550654c654837a5ba170a5d2f52a81951124919500cb5653c65384ca686f4d206530652c2e17a5d2feeaca50ca48ca40a738ca38ca31da2f5caca28ca20ca18ca10ca08ca00c9f8c998c9f,0x60465e87455980197f197e197d197c197b197a195d196627359e9593e08b301a80fd7122ecbc8cbc0cbb8cbb017593d29be735affd0690081c65d465d065cc65c865c465c0657065749d14cf564cc440c37872a550b3c2b2de32dc32cc32b84f0b6f66ab2da32d832d632d432d232d032ce32b832cc526a672b2ca32c832c632,0x19931992199119901331e1bd98e0b852e95976198d198c198b198a197b1d054cc486f6620661c66182e159780ba566146610660c66086]) (by decide+kernel)
def s11d6_99:=s11s 40 [0x948711b2344a343a08ea0fba0a7a0faa2e4ac80d160678063c003c2debc01418f75ef5f7401e63c01618f007a63a08300c75398152de9663ee8262262a63450040c14813d50013b087fd]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l6_99:s11L6 s11d6_99:=s11g6 (s11h 633 6548 [0x50d59964b346a6f2eb5acb49e9df29e6ecd19bb3be65159497075e932a8828b66d4deb5a29d52924566fab3266ace799296ff55095a252455104122e6f4122b5a1378b12ac5aa7915ad65263d51378ad7e5312c02ad7b35c68ab5ad6b5c49773a32ecea50d83b082850975ad6b37e76a1759ae2b7fe943009760ec6f2eb37971,0x5b4d79c93d648059a56c9525149e52a15130122edaafcc4c026ca9913080eece136a43f504bc3a96e825f02bc9fd9e52d9ab1bc7a25c666d72929312b4f2da57b27bccc0b602a88ab275512f0de2b69144e75a78ca99cd2a22a45da3529ccfe65e53cc1913084b22601226ace290fd4a721dd842a91ebd12f853d812f05ada05,0x8988689e13d27dca4245a91ca4cab86b6bae62a522956a572966a8de25ca1c0b553094ca544cc441806a43354d25257049679e88c5b55522e6f2d15132327f33927e48b5235496537b8aa412910a41291ab3b2dacaaaabaca5aaa2621737918a92554bc9972284de25dc153b2b5ad6b399396c144dedaadc9572ad29793b29a,0x6e0d502bc81f8a1378975ad6b0c180c14105c415e4afe1f9bd259737acbad66f2516dd52f151351ca55acbf4de5c90571d744aa9eb9983322684ea9e53da7ec91ca4e2acd14a752b94b152d94c6533951073a68a9aca4ae826206f25256514a5924549c522148e522149159f16da5e972a89a0e32b8eae629bd6e2604c799f29,0x94aa44a6411da015a494247c09fb60afa93599593b25644bd16b5909352284de25c4bd3669aa096448b013521a488e4e097815948bae6625f02b1d98537c15f4fd914b3161312fc5a4d66b594d66b5d2e25f82a91852448ae151511c88e3e097c2d6b59cea3f78ee50e838d11f8a1378975ad6b016c1c682c202c1816ff1fad7,0x2c04717d32f283af6aaa2644eb91cf816137a12e1e5173138d4bf5f6543bb09c8f44727122eb6987ea2c975401645515809004c4181693599f2bd3a8e393f6414f2fa6dc8e7a2ca6935a45c418166a2970bf1287ea0919633d58e3e067a5aafa0aadc0a3797e867a37ad21484bf456b5ad84de84b897825]) (by decide+kernel)
def s11d6_100:=s11s 40 [0x106938bf0a96ddf5cb33efaefee099f44c54c68c40dbbf9bfd8c14dbbaa4c08714cfbef77f3029af23b5fbef77f4c29af157200f93f0d140cf40a95e9647ba091122a46888104f504ec82147d]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l6_100:s11L6 s11d6_100:=s11g6 (s11h 611 6667 [0x510d528d520917130c6a8c13086a886a4069d82555aa10865e095a5b1a3c3ad500d4f8457039e8ded4f0d4e8d4e19349a9b174b97a6a686a646a600cf46f6a5c6a582ed4a8d4a0d498d490d488d480d420d418d3a8d368d258d1a0d4789a8e0ded4685c3bb1a6d1a8c1a8b1a8a1d65312665a8909550f2869d46a203f6c6a1c1,0x725abd3a4b5780ed0357634363574357200823570356e356c35563544352234ee689cf15a5c1a3d1a2708b5122e2608d5582600d510d5a849afd9d995ab43ad5984580c6f6ac84d5885dab01aab04c21aaf1aae00401aad1aac04c31aac1aab1aa51aa4164f097615aaa34ce7aad548d0f83b30d540d13045a0d538d530d518d,0xc41ab81aad1aa61ad01acf11bda921a851a791a7008f5cb39e5da5ce573b56b386b346974693068fc68d4287868a868a01d8c22e022d86b306b2c2e0d58d0c07ee039f85e9aca1ac90bd669ce953590246f68a422dc6b1c6b182ed628d620d5b8d5b0d560d518d6189ac20ded6085c4c01aa304c11aac1ac01abf1abe1d65372,0xe9a951a7c0ded300d210bad720d718d710d708d700d6f85cbd35bc35ba35b835b624d4a0d3d8d6d0d6c8d6c0d6b88ded2f8d208d6b0d6a85cdf8e737568b022e813106b506b4c49ad2366d688ba5dac51aba1ab91aaf1aae1aa71a931a861a7a1a7108e5c92b38569786934690068d868ac1d9022e4eb4321fba0e8009881bda,0xb46ad7e8d7e1da2fb0a90f84f07f7b456de158df6bec4d7d0d798cd7c8d7c0d7b836bd86bd46bbc6bd0f895af43df5f815bc64b2549d435c1cf544202c6437d3750ad798d790d788d780d779f22f296bb81b5da782ad760de72d22b5d635d4766bf02a76ba4e92d2a87f7b35d714ddae81ae71ae61ae512e8632250aee58c039,0x7d4ad890aed888ef6c405cba1e936dd52582a4aa1ba8e6aa21416363bc7d92b361e375cb40ad7e8d759dee8947d92f361c37649b87b5f835d4674d8689b0c03ed858d850d8189db091b081b021b071b063da56c18f615bb64b15499436b1a1573963e884858d0d828d820d819d2ab360436026e96895b0006d7f9dfab5fc377c,0xc7c1b6287a8b964ad5491437b1ca56bfc6bb449f6f6c78fb57cf51fb06b981e69e8d362879eb9e59d56c206bd8b7f363a33cad8e036c6c6bc0d1201d8d811c36c686c646e9900f86c04f0d5b1819f56bbc6c5c6c582bd5cc56b61e361c35fc35d870fd635ca72abe62b26c546c502b95cb56b79db061af43c551b62614aae1af,0x69fd32b6443bb3becd818d8f8d6c444d790ba856c73d92b5b213ad8a8562b92ad7c0d7883ad7ed738d8f0366c541e49376c246bdcee897b256c406c806]) (by decide+kernel)
def s11d6_101:=s11s 40 [0x3d2041a4e2fcb30133e519298718d8637614e84d281f682da9813f0d16067b0785b7a0c7d73ccb0cf4c08364e61461c6de93021d977e730dbbf3a660c28a6367cbb80a0c7800f33f60857a7f]
set_option maxHeartbeats 0 in
theorem s11l6_101:s11L6 s11d6_101:=s11g6 (s11h 280 5734 [0x2c06d9509109772d6c906cac6ca88129f0a946ca46ca06b940a98e939031b6304835b271b261b251b241ddacd8b9ccb086ed868d7d99d3fa63eb620363a36300d9b132e6da216163c3618360a36002bb5dc35d227dbd66903ee7c3f68d7403e9a6c584f2cb00c218d858d7d16fe6c806c484ed7989e31776c8c401b8d820cd61,0xd898cb58cb48c708c5a0c258d970d9681e9fd36c788729e47f01b2806cb50d9b8c251cd9b036c6c6cd46cd06bc065a01b66636323664366232ce3602366030923365e0d742174d224f4db0f196518471078db271b1e1b0e1964184606d960d9583ad7ed6c981b65c35fc32c6308a2ef9b65435b251b2a19b2d1aec196218441b,0xd8a8db2fa7b8db45184b6883628732f830b0499615c59f9b431b3d197b1ade76d08e65e86cfc892c2b0da08da00b3e8cd9f8cbc8c2a99f9978132d28743c038132cf6367c367a2cda32ee276d976185403fab589eed9e0ccde864e31c45ba012367635b3a196d2e6d908d9c8d9c1d6c5c65b061305d6ca4b98db371b3006d8b0,0x6d006e659f4cedacf8368c5bb726cf84b3d8cc]) (by decide+kernel)
def s11d6_102:=s11s 40 [0x54c40d7945ece4a6bc7347f01418d8f30b30133eff671b2deefe01b143ebdc008d886501429891efdb4a6ec3e4bfa0c3ccdd867a6041b27376598099b44c68c0a7607db08dd9817b01418f001e57c6587f]
set_option maxHeartbeats 0 in
theorem s11l6_102:s11L6 s11d6_102:=s11g6 (s11h 255 6983 [0x53a687ea307f567b38e555d4ec83e505ec9eae65db5bf551656773f67752ee2dfca8b2a03faff54ede7d9ac8cbb6b9fb26b7697677e2b24dbcbb6b7eaa2c904b5faf9b4add85be95164607f3379faa5cfc3cdaac90367e59b46f3959827cacc1bb766139dd85f71f34945908d3641e975cf3b49633cecadf4ab120de759f8b71,0x265add61daab2b82932d6ea0eb52f5c762a012c11a69d8a87a2afcb6a89c8986110bca1137226ef29bf5c7339aeb393e699bbea349dcf6676a9bf11a4ced54984ed5e4d1399daa970830307f474cb5896a785a676ad5ebd5a4c5a89b05e403a4e5e99becaea2b6bacb7daae15d4e85a8e65aa157271e878b7969316e919d5b6d,0x94]) (by decide+kernel)
def s11d6_103:=s11s 40 [0x3bfba28db84da7f418798598099f7fb2929af74172c2cf94cf9c008e0021d99480bf40c946c837e9f868b033dafa0a38795f01611c385b07f01e98da735e59470133ef0e3df820419fde1c7b800ff7f]
set_option maxHeartbeats 0 in
theorem s11l6_103:s11L6 s11d6_103:=s11g6 (s11h 368 6776 [0x1b681b6638c516df466df06dec6dbc6d9c6de8e3145b791b781b771b761b423fc53d961d54dba8dba0db18d7a9d5c62b6e634bca1b723e45588c00d86dc46dc06dbc6d946d8c6d08e314975e0feacae2766f367e20f77d726db86bc06cf44ddcec8aadb68db60cdb58db519da7bac3ca89b8db48d780b1199db681b672875e1,0x6664a2dd64dc389b86004b1b85332516ceefb704736f236da664a79aabedc20dc189b7e19b781b6c33353d15b841b8113c8ab20a87a4d808d9f9d4d1ce6df06aeaee1844bfe035018b893276e0c4df997b8753d561d56e086e046ddccd14f656eb370026dec6dc46db81d336fe12bc062c36fc336dc36ec66aa7bac3ca5e99b7,0x3726260f6e486d8049b6b5041e6abb287e043aa89d85e6890da81175b601b8913a6b50020f6e201cf4cd781f42ac46079426e4465766e405aedc78dc709276e346d7c6c0451abc2b7182274179837163714743dbd98a9e8b0f2a766b712371036be773b6de87f734fe5bf57e87b7bcd52f55bff50eec97e9785eaeea5e589009,0x6e886e84ee87acb03793740373e373c373a367a73686718a452bbcad448dce0dcd8de5ab7ff6e6844f42f385d5513e0678acbf6e2c5d6e544f9829e4acdc501f6f4d430cdc7836e64eb7300f8d56a144dc701edcb8973508201146e586d7466a0c6e486e346d7040148dca8cb5d3b728]) (by decide+kernel)
def s11d6_104:=s11s 40 [0x1100c6a1efd02a6dc2150385152d0df57efdca357efdcb350dbd111d0ded1fa506f50cf4bf0d16067ade02831e003ccfb6f4c9cd79660267d5310146bdb056b034c0143e7dc00419a513f7eeefff0a2803a77]
set_option maxHeartbeats 0 in
theorem s11l6_104:s11L6 s11d6_104:=s11g6 (s11h 378 3022 [0xd469cf87bbf4dcdd58dcd8025893bfe4cdea5cefd5fa1e9ab589ccc7097277edda8dda09db961b611376637643762376024de6a30663464201044618444f46ebc4edd70dd68dd0f5f8ce6a2c62b06a286eb06eac66d846c046ea86ea46ea04dd38dd30dd28dcf0d838cbbcda18b3f0dd20b780d67cc663063b8103461806e8c1,0x46e844cde28de20cc88dc089ba81937863332030c6736dc75ba71bc219bbd16f21a9339f77e9b9bae1ba01bc13ade009377e352424dcdd68dcf81eddf09bbd16f11a9113373c3778377637743520315a3373a2cb02574d9789e9dbb91bb803db2f3974e1a8f198f190904141862113f0bd0126a3849b9bac1b9c3addb8ddb1c,0x6de709307b6bf4fe6a704983db665461906f341b2e8e861fccff839e86c8588a0093353420f1d30e7a66a6460f6b3287bf7b387b79a983bbdcc1f9fac850cd4a8dd6e6f306f2c6f286a505d6f106664ce7ddfa77f9bb51baa175bc913776736b636b6379026f1c6e106e88e4de189d9921b8419b0f6f186ed06ea46f086ed86e,0xdeb0dea8dea0de98db35230de2cb026b7a472ea49d803b384c2166312e6a885d4ede88df3542315c07f56581353b20f64304bac868846839e99a9e03d3008a37a03353a0e9936de7883d99618650]) (by decide+kernel)
def s11d6_105:=s11s 40 [0x851552102091a0c1a7ed088d8e8225940cd001e3e7dac49f80f4c6d39af7d72cc04cfa25dda2a6bde347df25fbc68fb0ed41c11fc05063a3caf80b0c6c106d79660267dfdda205bddfc020447d78c6bf]
set_option maxHeartbeats 0 in
theorem s11l6_105:s11L6 s11d6_105:=s11g6 (s11h 374 7127 [0x5f47cbbda8acac559204c35f346a7ebaf8db2a5a80b90b2c779664a63b5e7e19e96ca3414bce59e09a634149cc78ac24e63c5ddd654acb064da62b5a6ff23d359c6ea9c5a601d8da72bcfc5966405669c2a4c29c2a4c29314dd52e130c60fe8e996af09c54dccd385cb1797456d313b3d65b44302d3c2f466af24d9bd49acb51,0xd615ccd8cc93ea2c4f288cc84af464b4bcbadcc03b122e945389493127e4660a807a2092d8c5696595be544ce39655807c17a679eccbc97eabd00acaaf850ac03e2264a579f15452f5caaaa00f81ce93a199b6aa2ae8ad6b299c937d56652495e195221a16a2752de8549e5ad693164823f89b4ab7a10a2a4ecdb4f255f2c62d,0x330260095c6da595ce6ac8acfd0e0ca97705542d82f49d04ac95ea0599507a00f85f2d74e01f01e7e2a79f8bcb7a8b2acc0b82a899e740a88705a98dc9314b300f83d2aa57a7165561bbe934e5e514af4c4c0baf8a401f0482984acf310f00f82d28657a525f54ae3b34e9b5d68b2c6ff27342d4812f4c247aacca4af484bcad,0x16b595c42de5ea498d7a354ec2d9a9ea4cb]) (by decide+kernel)
def s11d6_106:=s11s 40 [0x1998312c12104cf8cda0a9a062a6e41211fc05063c00799f6de9939af2cc04898d82c5821a0111f3ed064a24fdfdbbff444c7f6efee1137612e5fd05003ccfb6b0c0836bdf5cb30133efee89535ed0020a2bf]
set_option maxHeartbeats 0 in
theorem s11l6_106:s11L6 s11d6_106:=s11g6 (s11h 401 7200 [0x252803b0e6c01d9d3b293999ad04b0b08cd7ab2735ed148f5999094322986663ab695ea89cd5657084ad3ed93115b5c16725c5944d13b2500f8553f321234310232201d9c926a67970569ad8403b396e549a5cb7aa00ec18f2c3cb72a6129c69e0f0cf4dc01f0732ad262c90098217a69f254ac2b432d00ecc925e2a5cbb0e51,0xf2d51110b5712615526eeccc9caf984567c3edfa6e00f8899294adff26d75a972b7eb4eb3730252d26dabfad02b94a89a6788a88805ab1c2bde0d5fd78e560156cee4fd515a15929b728daacce32ef186bcb7b1232cf2ba4a89a4778a88785aa8b4df25115a8caadec48abcc2aeeabaf2cb579dffd0f71c52d504e93cf3aab3f,0xf5370fea6ae1b7cc62f07af9ac1e3ee74a8748b36a3959fb7e9dfed99695d166e4d156f8172c84996a665665473e4c968c532d52cca1e3532727389a3354ccb6895d14a65aa252daa50b514be72f1babd2522c9657ad185567edfa6e00f87992918d292cd00b08a3a6832d323295d3887a56a9f6f4ad796f71845a1d73051350,0xb2c96f1e5be46214df3954450cf157fab796ba676abfd16ba0f7395444c4998a541e3a60f0cf4dc01f0c5aa5c36e8]) (by decide+kernel)
def s11d6_107:=s11s 40 [0x5063df7bf00799f7dedfe106a9d616f0093bd20de515350dfd7efec9957efec6bd0b247f01618f007a63a0835009c58f8d5a2008eac33d3020c031d4e60cdb054c0023e38009d06298002dc7df]
set_option maxHeartbeats 0 in
theorem s11l6_107:s11L6 s11d6_107:=s11g6 (s11h 454 5721 [0x892384e380437be377e36f436943688362034d21eb78aa22416b024c1a48e310e3089de9b10123771801b8be38bc38ba38b836943692368836922f5c33390338e31d0317e310030fe1ba22c16b407ae8dc5b1c5a1874da43715844542d6446ee2a9c95d3bbc3db1005f646871641b6ce30c3f013e8d2df4359c338b038ae363d,0xf620c271c2d7470a06c805bf044602d7071cc71c871c471c049c6f1c6e19c6a19b201c5f19cc18821b9f1c6d1c371c6c1c6b1c6a1c5e19cb13338ca36de38d238ba37f238d038ce3394380824e028e318938c836f624dbe0d8f8b7d8ce33088b85ad8ce328d8f8e2e0ce48c408938b635a00e993b8c8338c607b8b4007c359e3,0xe838fa38f838f638f438943852380c37c02cd226f046e646df46d784f6d306d1459a4b7bccc4a1cb76ab8f238f02236223216c416be12be069675c771c761c751c741c2a1c081b1e16691b1e2deda60da58da28da58d8f0bd80bd78b7e8ce70ce68c748c608c428c421d44682d844ae9c26ef6c400fe84f9dc89883062095e2f,0x72d9c1b26dad6909364220f674c6220ce5b30996bf6c84cecff05ebac8e85b28e419ce160bda0ce90c4389ba01c383ae428e3b8e420e258de1099adfa74efc7401b8e418e058bd98ce89c9c601d8e3b080361be1147f72085db902277f938fc36e0385637f42f643900759d01c7f1c7539c7e13814007636a22f62339e310c38,0xe4388a085f09ce4c83a00dc7220722866cc0675c62307260725c72587254725071f87194724c6dc472486fd0724472406723c723872347230722c7228672246dd86fec67546228e72206e046758622c6db8eb74e3872006e37023068266e046db8ef07f390e2edc0ac750c12839e99ad4130076390c335a620f4d4db3a831126,0x39c8b003719d8188d1c9c1c9b1c9a1b841c8815bd3898381a735d236a4378636fc7370636602e9e23ea]) (by decide+kernel)
def s11d6_108:=s11s 40 [0x1bfcf5863a197614bb3ee9b77161bb743ff614ff5bfc076b07cf5d505003ccfbef6ffb1e96f00cb29c0723f0e70f420cd5d8d84dc031d505003ccfd82ffd35fc177083e4ddbc0837e873afde0418d6afa02721bc84e1e17f]
set_option maxHeartbeats 0 in
theorem s11l6_108:s11L6 s11d6_108:=s11g6 (s11h 443 7325 [0xea94ab4fd45149cf66526d354efacb75141235323368aa77d2c046056690cae98d2be2b18ab02ad0ab02af8abdb0ba89d146f550c1450c5ad1795f58330554304dc11430be21722f28ea574253d7313cf657357755d6dd5755cd57b517500dfde8ac8cad37718330e6c98ab06431222429c485966ff491f5184cbfe98a601b8b,0xee7b2bcab3aa9bb8b7f09d27979d4c9cf6da541e9df1d307a493e6136f63153d8c5e5d4cb6d6e35f517fa5624045142f9049bbea2627732926e6dc569806e4cc03609253717271ffa6564cca6f01c9ed1440be316eff24d94a88a5faecfb712b11e0a70a9948bbea1a97cb932d370af0a72a464c4a77d4c55a6eaa0a978b6faa,0xaa06f4d3c4dfc1eb04e22900f0affeba5e709a79fb289c4304e229017cc0ccf98351839164e57dfd25d2a0eaa4aa28c17ca3be4a5876fdb3bbfe4de8b9f6980371a664a6e35624c6a9a00dcb9157cc89c32b4a14493515b2f95a00dc1692bb6958921230a432b37916eefa6a8d8559f073d5006c1b0acb9b1fcdb55994609592,0x983d5bdae54f6b9797572ee5bed7f55631c625445242f9c333cb02ddeac501d19a4e665656053529ef05627c0f77ca6b3e9691353d792b13a2d3a5e9cde65244c4f5e4ac4d8b29547a9323295d856ba7ee12d3abbb18b6ec62b4eabdc8baa86fe8949e60d460e41ead347056b2126653ce9d12cfab60ac22b18ac22b3eabdc0b,0x74effcd1cdc966b56fa562584f29da952af321295d38e]) (by decide+kernel)
def s11d6_109:=s11s 40 [0x194a1b1a199a1439003db47001b4a3453abf7ee24abf7ee33ebf7f628ebf7f621687ba8fd68cb6bf3fb47fa4b6bf78966c44560ddb3331f5d8a92799f4b344454549008e8383f7f7b00f0a7e02830f585f]
set_option maxHeartbeats 0 in
theorem s11l6_109:s11L6 s11d6_109:=s11g6 (s11h 443 7376 [0x2ac9b96671925619187fe03681a698a58a56b95347170018fca1ced1cec0a2007431ceb1cea01ae31ca17543fe3240ffd1f941f1816ec14400e860da60698035c329abce748e740e7383a736077fe69ee65625c77d2752557ae6b8a6a95928d4e9566695758114a0be81acc99252e730e72897ab9c8136ae708e6e0a9f0e6b0b,0x9956d75a0deba8a60e780bba33789cc229817d429abcd652cb827dbd65c39624183718361810032818a109c90b781369eb5154d55d53555bd9bc87bbf6aaf53fad655970b7f2eb25aebdfbea3a0ca0b7b9de20ca05df81526b655078e983d9b9df7136d287a5df855273b82816f4940a9d3572cfc3a0a15c07fc9cf0b7730c94,0x1f1cfb2a664ecdc9f75b397af513a4628c45402fb00f0114531526dab804510755315afc2ab87f5b6f2e64e02581ee7a0e798db2ca9efcad9ebd8289d03144229e17d6274d87b9e439e232cabaf0fd287b764a27608a705f69d8a8e7a6b415200dc4ce74968ab339d06bb39e87b30aeecc2b6bad86feb339ce2bb49e0f66553d,0x147482aa94a922a417e02e00dc77d3d361fd92b9fc006e2b2958a73a9a9b0f66d777c3dcfd13f9cfc1cfb1cfa04ec1cf911510bef1277c3dcf21b73e0ed96ac530992764832a96ada4f9ad98bd6a89d6314a007607b9ee27a4de453873d84803b03f9f45eea7f2401f0b83d38e9bce7a85f68faad9abd7289d4314826e4f0f40,0x270fea7f3daacba1e9773dca9f9bde7bd507a4ce800e7f8baf8f8297a6eb]) (by decide+kernel)
def s11d6_110:=s11s 40 [0x723a722a1b9a25da1baa25ba3040a32fcb3012beff6f8636e976896e293f7beeff48531d0438a67d5bd7efbddfcc0a6bc8ed7efbddfd30a5bdf0aba3f04cf8c14ddbef30bf7c5129eb2fa7df7a3dafdf7a038a432aa329807f]
set_option maxHeartbeats 0 in
theorem s11l6_110:s11L6 s11d6_110:=s11g6 (s11h 326 6312 [0x4187410025c744c3d144fdd0f1d121bcee828e81804b0e888e880e878915939d081271ba1c3a1a0134012a363ee8389ae810ce86004c83742c404c004a0e850e848d77b6e840e838b5d9923741ed771ba0c3a0a261d275cbad770cf4c37410740c5cb92774085cbad776ef9274084d4e1e01b8d0483c9387ba0036e809d68201,0xe969dba583a563a54364a241f4fd5aa728139406d806d6251f0b6074a474a03e3c2fc86ba4e2728724eee930e928e9212aab64a47dae9186f2aaba443a423a403a3e3a3c3a3a36484cea87adaa5d806ba06b80e9d1c1d1b0f8e0bf11bc96b6a9d1a1d191ddd181d1725456c9099d535d160de54574547450456874405d742c7,0x98bcd5d2c1d201ae710dd3709cb037b0bf51d2b1d1f1ae61d3607bf1d0b1d1e1ae51d351d331d311d2a1d1d1ae9a0e980e938dcee9e6e837f1ace990ce8d0ceec6e1538e998d939ad2ba64241bb01ba8930cf900bf41a19e86e928e8c06ed9389a1538e988d9309d3013a413aea46e5f98d94d5d241d171b263b6ca6ae978e97,0xdd0d8dd9d4019d261d40131bba7e3a7c271833a7a3a322774f474f03774ec74e8773774e474e02fd80900638ce1e]) (by decide+kernel)
def s11d6_111:=s11s 40 [0x724a3fc97f48533efbddfcc3130a5bc61455d1f8267c60a6ee92043a7df7985fbef4cbf1855c9e898a7df7e45fbef0b51480d140cf40a95f9647be091122a46888104f504ed0a24a4388d8fefddf0c7f]
set_option maxHeartbeats 0 in
theorem s11l6_111:s11L6 s11d6_111:=s11g6 (s11h 353 7489 [0x9d552ba75d1d18020c2a70dd6773373533b2a5c82a3043617fa495f019a05461f24180017fc17ee2c7a801b007bf13f374992e97fe3bac43504de0c88e9917fa24beabb89b88570097f80886824c15dc433d0c50ca46e9d84dd25f087716689b8a8910aa85f5466e42ee3d382ca5266854a4c4ab5ae5c50b7445fc89b5b68771,0x31de4164fd15e0a2c2a7734c8dc77816561a93f645744afc93fcc84aea3768a2b814562cc6b9211ddc308c59546acd37e6c60c8b48ad85151c8df1e0911dd859506a37f0cbcd34631fb2eac52eed77b6b5c991ba0f49a3df02b18e93a6198fa828f8f7a34521e6ad708d70cd21f2c49a3de0879214d1d32d966010153891b999,0xcf4c34f1ad427605da60e2649acdbb6acac2d64305180a72bf493a72a13940d10251f0b606a151f164c1c157e96431ab2a9defe3ed59504afeaca2be24da63f603131efcb99091de8130ec598fd60b79ea7f]) (by decide+kernel)
def s11d6_112:=s11s 40 [0x7548531b043b1e1a2c0cf6bcb2930267f827e898a98d18818518716f7fb4c31b73e12fe90a63a08714afbef6ff4c6051f2f049f182ae86961f8267c60a6ee927df7a61574fdfcd3efdf12ffa2ecd2d3f04afbfd8c28c147f7]
set_option maxHeartbeats 0 in
theorem s11l6_112:s11L6 s11d6_112:=s11g6 (s11h 337 7549 [0x539423eaa702d5cd0ab2488b006050b310c6aad6b012609b79d63117bc0582cb37fa4c91f2618103599662b309331c98b79d64c22629d660165f046f349b5343c8df1ad66936268df1597477b6b92bae49c683d26f09188cc33d73784a4f18b62d1616eb0c5b5cb578937648a7149dda60384e583448535d23215387310a981,0x52af7e4eab78dfe68f0b727669bfc5a4760a88cd6640a71362d29e569e3599c401b056557eacb1b0a89f572a9aa66c235a7990966b0a79b572b57a88d3cd9628162a144c5ba62f3e98b3cfa688b5e4d597c212d37cdf6ab806c277d6b493ada33928a7482aa027207bf6e99b67154c1f436615d2caaa65164938e99ab9b15649,0x8df4368ab52cbc0acc027946fda0a934a354ae6f8979131234664d4ae8b5b3552d1610c0c12f7e1ac0d597814ae349d0cd10b6]) (by decide+kernel)
def s11d6_113:=s11s 40 [0x8714af9856f4fcb27c627e099f1829bb0874fbef304769fa5ca7dfb864afc3b576cc6293f2c8091fc1048d062bcb27d12204288d95e30bfe4f6726b02a5af2cc7cf04ce0c0836bdfadf9c630f859c96c3755267f5147ef]
set_option maxHeartbeats 0 in
theorem s11l6_113:s11L6 s11d6_113:=s11g6 (s11h 393 4844 [0x1be99dd01dcf1dce06ed68edd8ecd0d7a8d7983773476a87730772c76e876646c0c772877246bb783b6a3b302c9835e835d83ade3a3c3b903b8e3b8c35d83b720dd971d1d1dc51dc41a3770c6bb06bb7a3b702c623b843b6e3b2c3a382a9c26b7bf8fa9fa0ddc11dc013911db6138f13941dbf06fe5dbe38da56f7f1f746c4d1,0x93bb435de3bac3bc035ddf1274ceec8b1408df77784d77746bcc7664775818e9ddc1d821aeed8b3e0eed1ceec8eec099dd71dd618df0fbb6835db31983e8df59786bbaa337237ddca173b3835f035ee24e900b2f0eea03773c76a41bb923b8635da2c96314a6070b310ecd8b308d7b0d768ee98ee90ee88b168b258eb80e8f89,0xc0d7b898853048430d801d1be8df77a859786bd858b477b86f9c77a46bd446fbbda37ce26bcc778868c74ef4093bb82cae35dec1deb1dea1de91dda1dd91de8164a1af41312a60804b001ad086ef389dd61ab2b8d7a01af0ef3080361277944ef089d2777c43776c6bc446fbbca26d1beef20ef189af31de21aef08df38df38b,0xfd277f818dbceb148be68efc89dfd165e1df41dfc1df119dfb1bceb250ef98efd0aeec58346fab7e935df03b77e477dc49c6ec48efc0ef90a3eef78d77d865974761c77b6b9271bbee3bec2641e935d2306efa8ef985e9ae91093c6efa0dbbe6355bf77c86ee8ddf11b49693126bbe03bde324eed77b87784777c4ef60ef58d7,0x2cbe35d9338df597c4d77fce37d8df656]) (by decide+kernel)
def s11d6_114:=s11s 40 [0x303106a43fe536728b02a5af2cc7cf04cb0c74d7bf5bf38c61b9b0e658352c80114d7bcf76fa4298e821c531eade40d16067b5e598099f44c54c68a3081af749f9461c5bdfecc0c6dc6a4527ef7dbfe918147df]
set_option maxHeartbeats 0 in
theorem s11l6_114:s11L6 s11d6_114:=s11g6 (s11h 382 7572 [0xf0a0f098f090367844781c4c9aecd0cf030d49ad16a37840783c4f0289b492b3c1c3c0833c1a0d3dab329cf018cecc94a2bc180de0219e0b1e011963216301d981e0a1d971e09069e9e0809d81e003853071a6e7748e83e90d3c0e3c0c3c0a3c0827a095e0313c043c0224d5caa88a8189cb097b0aa78f0005e83e3e1d1be2d6,0xf030f118f020f010f008f1114c2a430fbc423c403c3e3c3c22cc1f28182a145c0dae06c435f3d07c71f5984787449c690ce9853d3c25ab3109e1c299564e8b2860a092bf0d846acc23c362cc00d1be53a6552bfe32d41f59801a37de1a1e19147de181acb907f9acf0b81f4d785861bb3833c2a3c263c1c4eaab320efc8ecd8c,0x544af1a83784478d078cc76681bc643c1e35e231a9257664a395e311e301af0e8f0d8ecc0b25147ad2ea6a486578bc78b878b4a5d5d9735cbc583c56346f1514bab5e221e1c16291e291e211954e154c1e2013b2d92a3ea7f0d1bc503c4e272e3c3e7272a272834266e76cbc4c0d2ae1e251a9098f0f0c97689993a59884f120,0xf220b3f0f219cf210f20893c8032678fc5c9e3e05d50ffa678f44b9aa3ec82105178cdc1fe6b5e1703ecf0b0b309cf1e0cdc1fe6bc62237dd9c28c54aff4cacc23c760de361e0e06f180f1514b2ac9a22ce182e3b362cbc51ab4b2bc743c723c702c682c9a199473aa48551ae0fbc6e3c6c3c487]) (by decide+kernel)
def s11d6_115:=s11s 40 [0xd18818518715f7db7d7a431844c54c68c40c28c38afbedbeb8438c67df7b30afdf7aa8afdfb8ddafc99576ffe293f0a95796479e091d209ea09da042a0c439941a957824faa4689290e186f]
set_option maxHeartbeats 0 in
theorem s11l6_115:s11L6 s11d6_115:=s11g6 (s11h 451 868 [0x3d147d916c0a311e541e4e1338e620fbcac24f2a8f258f238968612a08273a33c7c22d4183a3ca838622e79106c0845a4307070c44ef210f298d431879488fbca23ca03c9e3c9c27679346c0c6bc98183c47d1680c1b13c9627928493bc923be428fbc903532791c766879086c0c7918e4d4f218b180f2281b311f678f425841,0x268d818d79806c1c79a030b48fa2de184e567a0f8e3e9324ef338f0c830fa8fbccc35e6513cbe20da47990493bc922cb028fbcc635e621e611e441e601e5f1e43164c1b061916e0c2106d91b05483ef210f2f09dab2c0d8301b68f2e91f797048b68994e31e5b13549923ecf2d09e59193cb03cae218c185a2736273406cc35e,0x121a7b6baf0c8dc1e9676a7a4f0c0c6ed48ba06160b31093a1bce8241f79cc8fa79886c246645cc30ac495f86e60d66219e541e691279c87994791c4f308b308d840b1a0f388f3809e5c1e583917211700f970c2a0c280a321e6f1e6e03e4b1836d01b90d7a8e7a64d79b449d1710c2903ef3611f79ac79a870c479a470c44ef,0xd03d040d9e8139da419b972b373b46652af400379fc79f865766bbfced11932acc826768479f479f01a6768079ec4f3d0cecf89b786c76d46c3879e4cef3c0d870376e4767874c479dc79d868d6371b0e1bcf0e0edc0f3a834f6d30e93a641e935d2f033d30d3db6e48df49ddff1320f49ae970c6ff24eff89a34f6c73d35d2d,0x69ef4589e03135e05132cc83c08267a284f1bc04267a247a2078044c9e1d1dbc33b61e3d0e73d0c361e0dd331e851e841a358dc6c3c6de221dbd33bd062c]) (by decide+kernel)
def s11d6_116:=s11s 40 [0x89ec0a76134b03ed82dac23765666062268a50c274b18152dbbeb9667df5dfdc133e898a98d1881b728c94c38c6c31bb0a7426940fb416d4c029030960a4fd12204288d9061111a90a547df]
set_option maxHeartbeats 0 in
theorem s11l6_116:s11L6 s11d6_116:=s11g6 (s11h 282 7820 [0xa2ce552f0f0acce5895b7045d796db05ab3397330d523095967b12bf8834f6acca200e0b529acc8a78f98c355f8c160de8a9fbbb92c95356da2dd5755acec24dac8c3462b1f8d252827649a6ab109ccc9d36b5c0a8b433d0cd934790a71d353bd0efaa462f271d3326a18bc9a8c3505907a5c2b3409e361215576f4a9a432a61,0xc7e2296123f724f29c4a812a54ab9aac7035636163f11cb19f9271af2c6e2dd067e494bb533156455b9cf98f925e8b25e2adcc2c6e6c6b33a9aea77377acb2722a1bf193f72712af87f116155b94c9ecd08f3adc80f8e5e8325c2ebaab718235b8859f0cf7656e105a316807a2cfc2dc01cc5a622adbe2cfcb32862aadbc0adb,0x59a9d98ecfa66e4463b3119a9d9ac6b92b5705c988d67f395316adaab7ad4c9b22e62dacec0ad6a2315ad621167616b6a]) (by decide+kernel)
def s11d6_117:=s11s 40 [0x2842be9f8267ca4a6ec2e53efdc2fd06fd3f0d16067b5e59470133e1fe9faa6205bce146ec734520e10c5a7e099f38d9bb7ee14281f25f9660266d131a3029d81f6c23766014a184e963761a2c0cf61461c62288c147f7]
set_option maxHeartbeats 0 in
theorem s11l6_117:s11L6 s11d6_117:=s11g6 (s11h 247 7857 [0x1579d1ec336757b28e7b202054e85e7576557b245e70e7b086f3ac9c2f36677b20e593c5e687b1ccfcf630de77b147b1059d87b1c7b187b147b1058ece7b0c7b086ac7e2a94ae5c4e773241294ea42296ca74aa16a75aa48ab230b1f899aa7aabe2b3ebcb1b0d6f3906a752acec2e8235ec117401ec006b3b8b9f8d59e05cf81,0x3da6356657b481a7a59f44ad48297fa650554340441997db1a980441a997da1ed117d91b3754055ed01ecf0a4afb06a9cd15ed012cfae52d283300942fae374f57b3c2b2997d634d501104c95fd92b42afaa26b533794cb7958c8429574d1ecc12c54b535499ece130eb96957b3468decc398d555a281a7ae7b2c4d2014e75e7,0x1b927b607b5c6a78f944b69299562a174209ce696c615ed20bd54f7b5865a1818e9ece1927a6d73daa0d6794e9907a4d59546f6a09]) (by decide+kernel)
def s11d6_118:=s11s 40 [0x112c2cc04cfa25dda2a6bde347df24fda076b76382290d1d23f0a96dcb33efaefee099f7f768c44b7a054dbec40e114840428a888e86f6bf7ee37a867a9f868b033daf2cc04cfaa62028d7ba0ad60699467fe204d8a7f]
set_option maxHeartbeats 0 in
theorem s11l6_118:s11L6 s11d6_118:=s11g6 (s11h 277 7501 [0x565e4f0cf4ccf7000220c3a1a78e99087b5278d2cef33883d3d2799846e3497ca133533dbe2f9273bbe2f900dede18f57b708b95e9a13dedd198d55f1c4cbe30ca2bdb835e91199255f147b6c4f7b0087d5b4f060aeed40c1f0faa7f3cf870fea08d267b607b684f01107a40677787b5c61a7f33bba2d623c103db22e4d5f081,0xb328b5f79301fdc0ae04cf77890297a659904ccef08972acc82e4af770f768b340f730ef7b707b3c7a687b9042847b8c78384ed48f760f758f710f709c3fb02367b98e65c152e57ba87ba44cf740f739c995157b986bdca725eacb4aae4d7b906bd3e3d2473bc070d3dee309d81726a60a3cf71092e56bdc235e8a1e7d1e0d2,0x37be07bc87bc07bbc4cf7d8f280f7b834b9007c3df429eab340f7c8f7b0ef88f6406f2a6793852d5ef81a99ef11674815357957bdc7bd87bc47b9ce7a2c79f8783c76a885163857bd47bd07bcc7bc87bc46c70ad51fde4d16ff06f78]) (by decide+kernel)
def s11d6_119:=s11s 40 [0x164afc3148336c15366e66660c4b0484528113ab4099f19b41534cc82429693f0a96dcb33efaefee09131d058b04359fe8898feddfdc226ec25c52382247e598099f7f744a9af0cd4183214431aa91fb422360448a5f]
set_option maxHeartbeats 0 in
theorem s11l6_119:s11L6 s11d6_119:=s11g6 (s11h 378 7507 [0x2f820d8e55e9319de217011f031f021f011ee51acf80062687cc0b9eff1347f917200d85b57900762f4a96af3ca8256ab320bdaa67ba47bf84cf740c128d3daf5089dfbca62e4cfde521357d516bd183d00492aed61dc97b56bde60d2664f677a7be07ba87a808e55b45d431107bf44f7bf079444f081ced589c3e395e1fe01,0x57c247c107c0c31247c00784c76bc7c447c405a4459401ff018d95db006f840cf730b280f7d0ec08f8389218a933bf9ea223a56d3c242bbb5c24f4ef8781f1d2f0ff60acd00df0c1f020bd32cd0278df011f0e1de419803619f0d1f0c06b338cf858f850f848f840f838f7f0f729cf468f408f088ed68d0b2c74af830f8283fd,0xbd3e2a3ab6245dc311c4f7c50ebe203dd60e3a57b247a908e9565111760c461e3a1e141e381dfd1dd31db11dd11d8f13edf1d2aca42c822ca23aec229eacb20de391dd22dfc9e19e993c63a64f1bd462ebcda2e4f49e6c18dfa290d753de371dd0396681f0b06c37c2877946600d8659a07be443956641ee61f131f121f0d237,0x49e7311b8ffe3d9424f78ec7854775076c89295653121a39377bb859a01a4f8c0932cd03bdeed13de55133cac3e2e3d4e3e343e323bd6591e7119f1639965906f530f380d6fe45e479bc5d42ef2b2c4fdd5c0656588bc0f3709fbab63e280a574ef888f76093e303e2e2cd2317a7a9466d3e2c5]) (by decide+kernel)
def s11d6_120:=s11s 40 [0x1cb28cce8ab68cca8ab281468c0bf2cc05819f55b45592fc28c636e8a2889e814e84d281f65805b5014ebfc089a9ef2ba72a8c4194a1b1a143a1eda3fda092a0cfafc51d1fd885a1ee8a48490d1efa2a6a1bfafdfd8d78a7f]
set_option maxHeartbeats 0 in
theorem s11l6_120:s11L6 s11d6_120:=s11g6 (s11h 257 7796 [0x7c7c7c78e1d3676e5c9e35c83c69fc3a64f5cb874cd4f630153d27e61b61e34da64f6e41e3a1a7b24e83d1454db53d9327808837764c15e0fce548011155ce5597327a64d45d530d3d30e9932b7e935f1d1265aec83d99b4f6f8f688f6099d29be9ef8e08bab53d2bd26fe74a19e986cf8d89ac93dc493eb9f535e6ea6ab38ae,0x6f767cd467ca07cd44deef9a0f9989ea8cf990f9209df321f313ddf302ddf2f1f2e3900715ba3ddf2d038a024618e217ba5c5668966a173e52736baddbcec6380cf928d6ecadf16e5eb3af766df2c1f2b1f2a3b7ca4e4addf28173e4e7bbe4c724f9289f242dd17b1f233ddf221f21399f201226cc]) (by decide+kernel)
def s11d6_121:=s11s 40 [0x216d4fa428fdf787d8b6a7e9029ff8b77f7b112153f0446ec5094ff2ea4048c4053911b8b6a029d03ed7e46f593d1194fbeffcbf7de1d23101a2819e8152bf2c8f7c12224548d110209ea09da144948711b160e5b7f]
set_option maxHeartbeats 0 in
theorem s11l6_121:s11L6 s11d6_121:=s11g6 (s11h 297 7990 [0x2b91c90f712ea63b8826833612e15c4e48570e996cb42ba85eb3ace2695f9974741c98d8aea7bb7b95cab350b4c9d179444a0cbb13185fe900b1008089406dc03923bdc4d48eb5fc3ee92fd65bad708b327bad7f907436e805026e5261d7ba64bb6e2c841907dcc488e99838d07dd2f856dc464610b0718077a2ea96dc7dd67,0xe2a4c13164986132ffb2e1b740e586ce80381653e4eda00e0126958c8513b20f4b98ca6a1e5ac44b98c968a8c6212ee652d2d15b616eb067ab7e2b341e15d426557219f2eaf7e2f4c7ab007c8985098a685606d8c9850de75da7909b14c39933b680381748cd07ecba97cdbf12ea8c7905907a5c2b984ba98f024e130cdc401e,0xbe5462e1cb977de]) (by decide+kernel)
def s11d6_122:=s11s 40 [0x1f7a04afdf79d7afca356efef327318c4fc127d521c0a75796b87e598099f28c3814ed7b842d718845120a744f4fcb27df7853934a7e1feb77f619a9cc2313f2c9f408506f0fbe5f63a323616507d8267f927e518703edaf6171880fb0a77f]
set_option maxHeartbeats 0 in
theorem s11l6_122:s11L6 s11d6_122:=s11g6 (s11h 293 8025 [0x3d39b9967033a6e6e659f0e6cfcce207c89851c5a5fce7401c19d9b8403813277ebbe6233401e1c425344bd2d2876730d4c660bd7674d30d5b16ee867ab7e5c9371fd30cc500702e5c5eb7e55df35ef14b5189d00700a1e4f9f84e69328d4c8712cd907a5ce2738a4f9007a2e1e143f2cfc367a30e75dc3cc6430c9acf2ee1e,0x2c14c8b193b20f4ba1c97a61d162a9919143200e0513641e974494dcc01c1c944d7067a1434b87465aace63489744966e732d5b6ef078ebdf90b3693217e13349567012bf55506117a0c5e18a6b3d54ea6601e1c85b15a1c4c803c18a64b281cc02b8573266d08c903ff6401e0c40780dd88]) (by decide+kernel)
def s11d6_123:=s11s 40 [0x3f777f7451b709b188e4511f9660267dfeca4a6bdd05cb0b3e533e192837e4308866523f0d16067b5e59470133ef0e3df827e1fedbaa6206bca2f672535e39a31071c23f2cc04cfbfd9c53628d7e24fdb4a6ec3e4621b10ec8c7f]
set_option maxHeartbeats 0 in
theorem s11l6_123:s11L6 s11d6_123:=s11g6 (s11h 194 7053 [0xe086f3ccd9d33f0233f003ef473ef024cfbc9cf4e8e38099f6d09f59b29f7f1f7e1f751de91a64a8fbe8fbe0fbd8b9f7a1f791f771f7526caceb149cb7f8b3e0fbc0fbb8e180b148fbb0b438fba8f4e0fba093733ee6737945f43254e0f0c19184c9373ee02df7219afb88ba78279df701b76106f67407c8b866f9b1c87b3b6d,0x3f243f223f163cc0379f900c9819f8f1f8e08e59922070f9d19d6311f8d1f8c1f8b1f8a3a64ae023f123f1073232600ea045fc1b7c7e1c5c2031ca3f8dacf3f0c3d3c73f0a36967dc87e107dc4772faf8fc20fb989a64b8c93b20f4b9f39079df731f8339f8233b6ef98d32585ce25f381b6a7e0c7]) (by decide+kernel)
def s11d6_124:=s11s 40 [0x12e430885d123f2ccba254dbbfb12341834fda111b1d044b3efae598095f6889b70ed41c118868438e9fb440dbbfb08540e1454b437d5f966adcdbd111d0ded0cf53f0d16067b5e598099f54c4051af7415ac0d367fe14187f7]
set_option maxHeartbeats 0 in
theorem s11l6_124:s11L6 s11d6_124:=s11g6 (s11h 227 5758 [0xfcf9cfcf1cbd60fce8c8c6313be7a2cef2f8fba1cfce0fc98fba0de79b2d5a28ceadd3f362e2f43b3f342e62f43e1aef70e7a6499b4defd7cf0ce3a67e64cecfcc0fca89f8d1f6213a8ffcfcb8fc61cfcb05e99f951f8b13f28267e4c7e289b2b518cdf20f600c64d09d907a5cf9d8dbf12672f4cde77e207d84668fecde716,0xeb1f433979e13f523f5073f2a3ef027401d89f42003d10dfa617736767e747e5077a049fa7386fca0fbb1565ab520fd316e90b3273f423601e8f5006328c93b20f4b9f40003d1fa01b1bf4418dc3f3e3f3c2700f86d2016087cfc7e9400f4e6d205fec7e907e8c00f47b205fe800f4e1f2d2633f4418c827cf85fe45cfd08fd0,0x4fb40fd506338b97]) (by decide+kernel)
def s11d6_125:=s11s 40 [0x157afce15e083e58f03e4d9d9f21142af2fce3661457850a620f94199a143a1edafc495067d6e28e821687ba3114b429587e336c15367df6f733efb7998312c12104cf8cda0a9afdfdee41214fcb3012263a0b16086a267fa0c7f]
set_option maxHeartbeats 0 in
theorem s11l6_125:s11L6 s11d6_125:=s11g6 (s11h 290 5807 [0x267d1c7ee07edc7a9c7ecc6c3d3d4e33f660d3f6c3f6a7896c3dea61fb41fb30c6a13f602e7d18f12f530fd98da56f7ec85af2b34e7ec42b34f77ec06c75da4cb874dc01e8cfd78b9932e7d1459dfae1fad1b0f6ece366dfac1fab1a1e93697bb601e8bf68fd187a5fa417ec1ea218c6813b20f4b9f4433bf523601e8fd40de1,0x667f2066b3f8e2f7a7f18460c7f146a4dcfe20976ff7f0c4dcfe11dbfdfc11fc01fbf3387bf7c70e9930e9f991f8133a649d07be9626bf7a25c9a653893a0fe7d284fcde7687bf7824d87b194e72e7d20632981d27641e973f76260cf4c83df981f801007024fa41c6528fda039e99803d1fb91fba136fb7085fbf7218d63f64,0x67e7f3860b2c7f347f3048c20fe59c88211afe50fe3899fc91377bd73f84327f184cfe20fe083a664fe29cfe003a]) (by decide+kernel)
def s11d6_126:=s11s 40 [0x591ef82454827a827687108ecb1076a34272901e82ee5893c53f6c482c04cf9c6cb7e20a14361394fca2bc285314a4fc2e53e715e17e8192d901429892f5101a8cd6d93f2c809157d0d9cbe1f260e8d108a0bb87ca157bf]
set_option maxHeartbeats 0 in
theorem s11l6_126:s11L6 s11d6_126:=s11g6 (s11h 350 447 [0xfd9fdf1fde13fae1c2e36cfe6891bf4c34fee8fee0c993fac1c2c73fb63fb43f8e2620944fe98fe819d9fcc1237e90dfd9193fa43f9e73fb024fe309882433bfa2726dfefe18feb8feb08c286fe09fd513fa824cdbfce15126a67f4c7f487f44385461f93fa03f9e71c2a3f9c1ba03f7e264cdc99fc51fcb135b8dfb12620881,0xdd11fea0e131fe9125f553fd21c020b2c139a30e99b9c1319732e6499fe816871733fc23f7e72e27304997bd6a3074ff303b2e5a1c7f90e59f44c37f9ce59ec5d7f947f8c1a6ef7ae7f9c61d3fcc25a1c64c96a31fe53967b1932cfa2eb3fc83fc6727f887f7ce32c8499fe109cc37fbfc03fbc2667f80e27301d83bd1a6591b,0x711870dff17d576487ff0701464c9db41eec28bde8ffa070b08c306ff03a62f4c39e86993e75d7fec7fe84ffc8b4b899ff81ff717bf170dff639d823aff18b86b4989b6bfea3fe82a0e27e81f341bfa104e0382167a4ecdf77f9c263fe63fe43fe23fe01c261c04262734497d57fc04ff78dbfdfde19fee1fed1fec1feb1fc10,0x274daebee036a20dff50e1]) (by decide+kernel)
def s11d6_127:=s11s 40 [0x1b72422f1f9bdabc6f506edb2fc32c3b2cc04c7f051c0ff6c7c70e13c38196d7f040ff6c81963f049f5497826c50f87bd72c8093efbce23441234e670a14689653f04cf9c6cc2814297b62594732afd2851ef920a0549ff11657]
set_option maxHeartbeats 0 in
theorem s11l6_127:s11L6 s11d6_127:=s11g6 (s11h 349 8189 [0x4634383425980ecc4b6461039a1668b55b99730d278a55adae80922e2b54e16645a4c4bd3274b9adfa86e003b2384ad512e19b7f8a2c85918c0e0716871935230604d843bd0cb237f9c977297d6ac9d675d1dcc8cf68c587030beb5fe5593271fe15b41f3baaf805cc8ca3141c0a264bf856446ab6a23364c94a402101d88316,0x26e590a1662bd5b5c123221c4626876e0a1496b65ad0a14c3931446554b43b8129522c935cccc8e8c4c72acc8d4f2d2e3167a27d54356d745f0449b8c48f0e7a65dceaa14c3af795326a6f9a48c7871092256c1364b83b51b90db53100925cf9b86686da9880490e0a193f21b75a27cc3ad994d415638244e93307ae998ad6cd,0x262f4c932f7b2e6e59d2c95c2c9d977964a4cb5a09d4cac969187742ab29930cfe65e568d2e662531a959333]) (by decide+kernel)
def s11d6_128:=s11s 40 [0x1651c04c7b6e0c0ff40a388d9014db1d042b3620536381c2b7a0e085360702151c103fca23e23a4fe516605c93ce05fa5e39a591f1af6c9cd63f79f19b60a9b1fb9999b319cd1b2b28267c54d5f99b22b28066b64e691f844b65f]
set_option maxHeartbeats 0 in
theorem s11l6_128:s11L6 s11d6_128:=s11g6 (s11h 254 7186 [0x6a406824c9ab130dccb3c06672c5c3406a3162acb130b93326ac5c280d080cc64b94060250190380c45ef4fb98592b6030202f196a31ac8ca81e307139cda6495f4c9324cbb663b405670e7a6e80b880b05ef50169c9a02c2029133405640543405477bd76cd2665b3e680a42f4c5ea028132f7b2e65cba5e99262f4c932e16,0x10220c6603f1321c06c12d207ca24d0219021094078267b3c5f2c80e85a348110810c81087dd42bd60412040132657301f101f8a03e1407a2e4d80f01d4070225a00f9080ec4ae530e98701d0cfba083d119724d80e4499407035a0372036199a9908f1261d30e7a6499006c4]) (by decide+kernel)
def s11d6_129:=s11s 40 [0xdad3f42561667ca4a6bc2e50b3cbe19217e9f962f8df944194a199a09291c1474bcb27deb82435b42e74fd84705c0a151a32d4fcb30b9ce703e0b27deb824fec0ff4691253f38599fe041fe8939b43a0fe70b31fc1521011c1236f]
set_option maxHeartbeats 0 in
theorem s11l6_129:s11L6 s11d6_129:=s11g6 (s11h 315 5767 [0xd8389481307df46dc843240ffda712041d8715902587158dccd9d937336d021b17a81204dcc9ed0204a39267b406d9c49edbe1d025096941bc93c09240902184cbfed7d946da45d9d7200d84cdf38b38eb3a4c93408e267de06d9846fa4e863a0128811c7ddc6d9481184ce180df38df3102289be71264d61a7dd84b4c0cd16,0xdb809a04411be9dee1b9be37389c8130810c81505f308148813c76c0810c5021001b0fbc8ed80db78be610210e409d0298df38e027c08224fbf8dba90208803619b814481384f00d8811881007df86dd04d02008df4ef68dc3e378134812c814881446bcc4e80361b712034140a03604f2e6cdb9902709de239904c09a1c5620,0x5bf818038e8ceadfc0bc36adfc0bc340b62d4640be200a4817881748170816ce6d07b52b7fcb3aeb73ab7f02d09b38ec1d91c5c0d4bf8168465c1d1c5a3605920582057073d326b30ebdea056192664efc08dc30804a1350cbd370a265ca0551b02390220fbd0]) (by decide+kernel)
def s11d6_130:=s11s 40 [0xe98137294509d065946bfe23a94bf1f3044880bef3c2e4a207cd1f0b9616794947c3cb202442745574fa25fbef28417e10a8d229a7e59884ecf9494d785ca16785fa109512bd0b2024fa042882ae4193d11c0c92f57f]
set_option maxHeartbeats 0 in
theorem s11l6_130:s11L6 s11d6_130:=s11g6 (s11h 420 3634 [0xdfc0d8340d240d040d640d42e49d7340d26ba6da1ec99274aed0341aedcebac9d372ceba3818481804664156fc756fd9b81900f818c77d45f404e9b936ba3818838ec466019bbfc40ce2b7fcdf07ad603be82f9c24c9335bf5ac8804468198819481904ed6fddf23aff189e06316af136d81882990a07266fad38e8818438e81,0xe57503e1018036ee9c6a281bc64b99265ca07b39ed21b5a180f65caea07a202f06c9fa71b9d0368d035093a81e467b50503881fcb8759e07c207b207a3ded03c8d6466838d8465c81b881e081dc81d881d481d081cc2f5ccb3c0e473c8032781c44b3bc9226aea4f03810378af0371af6ebadecf0368ba03015bf5d03610178a,0x5ea08019e40201120722065208913410c41024062327d7c4cdca0dc98931c84260fcc822c4990d2e822882244c80291264d822066c73d326c10e3410c33f0837242466c39044d0fbc68214f7c108410624d0411040819e99005232e820064a0311940d43702e902e0987401483487034902d89a07f207e1265ef81a01d40fa32,0xd04a90419039903a90469041102c102b90460a0943df049903a10491048902c1048104790471046893411824381fc81f481ac817c1d30e86a07e19b9612665d0331cb590]) (by decide+kernel)
def s11d6_131:=s11s 40 [0x4549d310a7ee869d8095f74a9af181289f856a06997dd7c440ba23f9447c47456a9f964045f09b4a5468665045426d1a36d2fc12be136a9af199436d289f856a069a7fe23a09b5fb44fb290a9c3ee13627e59809815ac0d363fe14947ef]
set_option maxHeartbeats 0 in
theorem s11l6_131:s11L6 s11d6_131:=s11g6 (s11h 380 8334 [0xc8d5884041a0a13941401cc8674c9235473e2018dca09f38ffa352413c26ee3ff04e904e104d88d409413235e94852b7302467439144c1fb893a4c994abd21c13421de9492ca474c990b56e95b9717d1144d94cd922929b4ee91d941320d9a09820970acaf7a6df304a0931895ef1d0b412c282544aa66253691e1b54cc49a91,0x46d0e7c40c1266505507371c8d988d90840b1a0a738ffc13c41564154510abe908d888d70724051d0a0a91415017a3fe7369ffc3a7114743746b053873688d80cdc992e467f9c7369053104d8dbab0e99260cece391c49ba0a605d511af18748d690528991ac20a420a320a220a0209f209d033d3732cfd04e03a66505107329,0x2e082cc66e82dc82c882b8826ce273882e082e04a0b113c16224f5c83ab738416e1cca23701c94100b05b1059905a905a1059904a9d1fd30d0856e6c6502c82c8399046dc39245d0588e188dccb3c15a7139c324ca6c80528dd996a1ff682bc82b048db0d0581d0579c65a83a82b848da8c4e707fe0ad20ac3941561cde36992,0x417a1c9e341784176185a413a41741a041cd64172237c76a3ea0b90e5102b809cf1873d100acbba25665d058905b0ccb9a0b120b6128]) (by decide+kernel)
def s11d6_132:=s11s 40 [0x6f506eca2fcc0c1f0ad54c78ae93e1a65151f0f2c80911e50c853ed10334be738a344265f82f8c74642affc54d7909944fc2b5034fe23fcdebf31d47be34e8152bf2c8f7c12fdf7aa5fa05789ea09da724083748d0c093a6377f]
set_option maxHeartbeats 0 in
theorem s11l6_132:s11L6 s11d6_132:=s11g6 (s11h 434 8364 [0x2683a68340833c83388334492156e7846e43930649a0cc20cb1c0f20ca1c3119be412256e744dd064890d07e3fa77e0c820c723fcbeab328cdd21ccb3f09e0c61ba11df4d6c0cf1306290621061906108e2b7461f361c9610ca038a17a6493bbae3fe735906090601222c17e1cd61ca426273ced47e0bf1237e417c31eae1ff1,0x74dd58c9993f21a77e72c99e0d312ef960d21a0d020d013c7f4ef8d1a56e98830482f0ed1c10e54177cae398ca0cf1482b212c19e41982771cc49eb91b56e94830082ec4700394c4c938e641a43419c419c278fe35c8fab74041861cde246ec393871c8834471cc650668966224358334832c4e93d7240adcf9061073708dd07,0x8b93a4c9e8e5c3a0dc126ecc4e869df9cc22ee0d920d41373266ec8e664f65c7301d06c0b9264eb589cefd9bddb7315b004f441ba41b82836c4a0da13274995856ebc499bdc8ad820d920d81726ee835c71cc1cf4cba0b11138a992682c4835c49c311a0d612602948354834c32d43ff0581d349bac13a4c9e8e5a3a0d520d40,0x7bf967683205ccdc7f64bb9332777fa0c719d156ee04b8e7f096a0413074c941700ea0e41341c241c616974957dc141911c30e7c141a8282d482d064aed938b0710802f1777368384470839ec50598c868641070106f8d06f099bae13f21a77e72e8941ba26e64cdd6]) (by decide+kernel)
def s11d6_133:=s11s 40 [0x73a90dda2476b067f1bb4fc495051d0f750dfd5e4ca835e5139ccfc6841b9998a281345a38089d05b8267f726628816e1f9660254c7ba1236066aa60c191426c45ea9af1235f844a7c3b53f04818f08540e1437d57946a166947f]
set_option maxHeartbeats 0 in
theorem s11l6_133:s11L6 s11d6_133:=s11g6 (s11h 347 8421 [0x6cf4cb0ab77a238a1d082894c868648b351342c9c28144ad304ce62af2ae1d98f935262b9350b70427084cc99b228e307428cd432a7e662585270c4485374d30e8619e990bf65cfeab2434a1055f7429a3881d022cd0cad6621852aca932f7a5a8c42b461cd5ef1616276c6a120147832f78e8473d31c9f7f3243e165cc93636,0xccd4c999a3a655290d72ce9334d6558795bc017df123941d1812d8085673e937bd2699bbdeb31cf4cb9c7311d8a99bde8534dbe6a2cf66656394762b094d6458755bbe17de1552142a168e488e38745074404b582148b9b67ce398d8ebde98ea55fbca77e542911c80e890e7548fcc0949a8cfbd1d0a9bde8044137bd72ea5ef,0x4b9752e5d1d110030eba9725d5c92ccade58991cc0e95172f7a6a3960b265cde50cc93af7a168af7a48e58]) (by decide+kernel)
def s11d6_134:=s11s 40 [0x588384127da263430b41e30e1470384add3f74586c04cfb40e16bc98c9015ba021536070a1c09ea74386c13d4e851d0620647e6fa6f44451bd028d2a7946a0b35123f683813b4e7f0d82769cfa39ec73c8fcded025e8939dc6f51a4151bd7f]
set_option maxHeartbeats 0 in
theorem s11l6_134:s11L6 s11d6_134:=s11g6 (s11h 289 1071 [0x208418840c499b0810cb874cd08390830cb936ffc20a33420836ffa6840c840884044a1001873d324cb9e9990d5bfe6ee762f4ae3a6ced0731ae36d7593370e7a684001d7218eb97e0a3a64fb78de706faf5c3ad7ae4b90dbcd186c8dd2e4c39e99324cc99bf956d97357326f7369326b2e59d2ce3a62f4cbbee3a1e61d37bae,0x64b9fb280d8845018581b7265cfd741ce422612de0c2a42183dc62fc424244e8450844c25c018102f4cc975ff18504d08910889087830a0d1c220421e3535ff8414e508710868d14f41850842884041c2183325c99369908e0a3e1a3018930e10b1b0850c3099084897067a841c8410649973f6e6684]) (by decide+kernel)
def s11d6_135:=s11s 40 [0x54afcb23df048d17e7728bd29fe8d0854688c53f04cfb440b7842aa4fdd1dc842abe808c51d169d128152bf2c8f7c12342d84d28d0a4a40ea0f1a26ca7e099f6881af545b0215080525010a9b130510364819d53f56720e12c35f]
set_option maxHeartbeats 0 in
theorem s11l6_135:s11L6 s11d6_135:=s11g6 (s11h 386 8459 [0x601a88498bff08b0d092829f10921131848848c509183031091007f83089090805a003503b2cc825a185cd090108f908f09924edacc62ec23a42383611b1a1192a7c9a0348b94234422e34438211900692ffc230422c334230264d01a46421a1c21c17fda1172116192e7ec8d45844884381b674cba11511cc2224220421a0ae,0x4d08d821a021c17fe11a1a693266df02f59f86ba9ba1280616112e80c1236f83264f13af2e5730553bd5bd744eabf39cbf2109810979093830a88e6874b84b9830403ae435d5dd09710968a12c212b12d2e3425442522fcc36dc2f611c2128212715ad15a61508146208e60a4006e50605033d7337a9aff8c24424c0c240c0e2,0x68af17b134aefb7c27e2625bc84e084f84fd09e8b83ecdeb42784276326b2d59ac326953336860e2a7564c93a641e936137213a39730c1a2ba49d675d49b09b1db05bc32bf6855442724270229349433d27677e8e8f9c0e991a16f0a13721362a85349535732cc8426a36f8426842662684c84b9426235666126cbd326c23632,0x2d0c32e59d97218404eb936ba9a13912d0c285101b428642842193455370a090a008e7074d04ba83078b310aa654]) (by decide+kernel)
def s11d6_136:=s11s 40 [0x1076a7da5695f911a044a1a1667d11076f24fc704b21e7c66d82a6c7ee66604cf8a9abf726640bf0f50dc88d8112c2ca680901f1ee34278d03d58eb929a076b5e112813e1ea1c890076a7edbe09129e81c2112a434578919200cd7f]
set_option maxHeartbeats 0 in
theorem s11l6_136:s11L6 s11d6_136:=s11g6 (s11h 344 8476 [0x10a691bab7b842660a6848084c88530852c852885246f900cf4cd19af427842583167a60163456f785fa01d7284ac85206c2764254284acb7547684a44c9ab4b8c92cd02d222642fd2d6038e0346ea74e09428e724d0a310a30e1809be71470aded8c4bb830e85e9c30214518bd428a266f906614c9ab318c3a64b331d684c41,0x6eae850084bc3cf50b10a13e190d3425c24c9b0b08c93b3268580ea5d09e909690af90af10ae90ae0a1521285304c942a22e852c50ad10a810a70df09c74f10a390ad8dc942b22e8534856885644d1bab7ba25c74e84bc830f03a68560855c855885548550854c8548854485404a14a21491372509a02916968480853c5cd0a7,0x10f2e56fbc64b9c053a16b12785a841659bfdb4d1a6ae6fb0e59f9218e2f56fac64b9c123b9bea23f807a342d22ee1c2d072cdc32faadf4874f84bd8cb9862610d6be98bd332cc872d0c36f83462bca1642143073d3067a859c5192c2cc4284742cc2e66e1412130132cc8277c2ca327e599050b210b196f]) (by decide+kernel)
def s11d6_137:=s11s 40 [0x164045f123448d25f97e595f12344a8f97964049f44bf42b4e8f2f8668b6a345de86ca9f9667d12dea90ad5f0cd1234fc60cb238d03cd0e940225123fd11c0fed1529e590127ec172327468eed7e44681129f5497b42caff2449f876965f]
set_option maxHeartbeats 0 in
theorem s11l6_137:s11L6 s11d6_137:=s11g6 (s11h 377 8555 [0x303b966e1a75348e699c0017242b8a68e67a56fe8473c3a884992e6c626066d1fd92498ff3dab7f2325ce399c9d47f6fd059a1e189051fc59a050baa1ffe429018841890474c18904733e2b7f03249f3a8ff1fd24cfaadfb8c97500bc139f95bf613386237c80f37ea0f803d07ba3fb7c82f966c199bf11bf01bb93698742c36,0x85dff32787b0a77eb93b6cefe1d5ee59123b018b0e4cdef0c5a0a3aa0c5a3bf118b44ecc01d8cd8d0b24c2be431a6912aea2b83232ee4318bc4d8c56267e39ea2699cad6933a4b3e2b80e2fe02d1d111d00ea50ea4097c0628114d319969dcdcf5702449d159ed5c0317ef1324d3e2afdc217e3a098cd938b4dae008b360b85c,0xb936b991bfcb9750cd86c864daa626d55f9b4f0f65dc316f6aac2b8799dfad932a9a3265535993b3601d89df8b2d3f261f526d1d40ead1e63178932ddfb3bfe6e0f64ef15c9333bf5ac87b2cb4fc987d4b3a3ac1d601cd26]) (by decide+kernel)
def s11d6_138:=s11s 40 [0xc1282de8bd65f8270cf907a24fc2c50434bee3a220bd19dd123a23832f4fcb2022f84ba10a3439e82de12e8d17897e0825d9f1cf42f1449f858a086a7fa23809747e598098162c10d63fa2263670c09754a444e83d5135fd11c2a7f]
set_option maxHeartbeats 0 in
theorem s11l6_138:s11L6 s11d6_138:=s11g6 (s11h 321 8580 [0x32203475984c48cfb433e35ff9310433c35ffc33a43384336130e27094650cc8ae7b913950cd0e1410cc0cb261950bd432e432830ea19621933b3b8604324433243302a1d5c24098006321a18a2270c5933865c865868644864086548650864c4a19221911268640e863c89a50c49534cb3a67098e42d5ac82f4dd62bc986381,0x34c1d6e1d6c131e26869c6bff867886a486a087557f3098e098b063501cd073d7ff16b47fe324881cd19ceb21a70649098d1a992e42398d19248694866c1c34c3b6a86341874c5e80ac1a99b0d284c603a8690192063ad4868c4ca1a221a0219f219d074c99287c43420e19c074c898521a2064521a10eb4098a1326e5cd0d00,0x368c969128257f30d88b580d0d810d790d610cd8d01ac865c71c064dd41ab868343600c8a13280c6e38e0432c27ce01b0c3a115c331a1af0644099306361b870d58d01ac64994aa04681bb10e47fed0d690d504c90a1ae21ad1a21c90d604c880358ffe1ab21aa397343520c9a0d1d70132033e932542aafe8130c43500c984,0x436e13303ff86a886d8171c686d411d08674191c86d0265c50da031c90d98081007110d903230]) (by decide+kernel)
def s11d6_139:=s11s 40 [0x2af72fda1a3dcaf685d7721a2cb32b5a3446a8657993f37f57932a0d797fb9999128113a0f304cfee4cc890152bf2c8f7c1174e95468a64bf05d19f299449f858a086f447c2a57e591ef824e934e914083708e3820f7f]
set_option maxHeartbeats 0 in
theorem s11l6_139:s11L6 s11d6_139:=s11g6 (s11h 358 109 [0x8f41c38833e1638e074386259e199399bcb73e143870286e4193444cd031e0e380d0cc10a30999409e2e5ff0870887044f848f838f820e1b8bfe10e010df8c8eb875e90dc032604cc831d89d266f2efbe10437c437a250800c9ba1bc1c353a16c21bb21ba21b921b810ca0a4306e606380bd3325c99ff8c8e436e0c8e0c74261,0xbd16b012ceb9c4313f36adf8c860e1cb12d6033b02388443a0439e30eba1ce21cd1323b01d8013380c84130c43940da1cc13336dfb5305c2051243964394287244a1c813276d478e9bd0e3882e1135f0d12d22438c338e024c23410e290e2021c8ffe1ae219e16b01f0c1c3e1937313360c7c130a438a2d602e70f44fd9d5bf1,0xe1d7137deb97572eb11ee0cb071bf7865c18de32e08f1032c9de8cb81e7a6870c61c3ac0ed0ea99d980121d221d021c01259a087388708659a060008734870468744873c86fc6e49a1d421ce21c121d31f1317ff21d221d1219a13e242ffc23b21d862851c4a1c621b1126868cee61b437c25ccd6f2cb97fd39adfa77da1cc21,0x1ef4863a637d3f5638a63570e9fad12649d91bee298d1cf4c6fd47660d64c8d]) (by decide+kernel)
def s11d6_140:=s11s 40 [0xa3a2169d3e3a740997a6d1a84d26540d7f4ca3835ebde9f9c090284b40a9ee47de7bafbe7855ee67dd0d1b1ece6c67956e1d363a175dcc6668b63656b674b8260cd966dc87446ac32bcc08f8dc312846d204a1a8cc2429f38110967ed055ee6f]
set_option maxHeartbeats 0 in
theorem s11l6_140:s11L6 s11d6_140:=s11g6 (s11h 367 8663 [0x19785adb4556f26981ea3d423be0cba24fc05c38667066711e916633004d3032f8333915ab00a23ba2d76b4ef0988800cc67693f0170e479c47705da10d85ffc2200335024d30ddf49a62285600c14794476c5ef1d7594d7aa8fed7ab25dc364bb874ca2b57150e5efe47683b344d19684997452a34c32d9ef64c99738a824d1,0xf57160e79fbe667359fbc4f054cf346fc66b67ab8ae3010268c5580a266937bc6767ab8ae1bf33e4df2fbdbf566d96efb7a3da0934c13460933e23769a10d85ffc2200334076c07671332680268c198c3b5ca993520acc9a31bbde762ae7014499826dcadbddfde15fa79b758b958071370b6f6e153be2f5601847ac3b58269c,0x93bfe6e8d865eb9337acb9007e24ccdebd3469adee90ce632d7a59f3910abdea3fb82a13705592e71cce77d4f451b25ce029c9de44a8b84b1aab0183bca7b29cd66c85fb2d1e0a9928d96d2571606024a9b2e147bc47843b683b3c5d3f793500cc42e4db8e637bc53b4a5e9a668469462ac0593347b83b64d9b13540cc830cec,0xc33b0]) (by decide+kernel)
def s11d6_141:=s11s 38 [0x1d5a3aac7548ea71d4a1dd431386251d460eb428385f10d427892a34a6624a8d1de892a3cb8424a14e8cfa750860b049719f46928c51d1a5311474694bc51d1a33f452d429d10b47042d2d51c10b4177f]
set_option maxHeartbeats 0 in
theorem s11l6_141:s11L6 s11d6_141:=s11g6 (s11h 400 1653 [0xf102a89a3ae5dce78d1d0fd09d77379e0551a1fdcb5d3dbf666c3db0fc878d88fa078c8cb83edfb6d2f507e8a5fa87e03c6c6d1e303593297e9a9fbc1cf213c0361287dce87d84e1ee7e8da773c5c87d487d073f473d064df24f87d06c3f939fa43e2743e630e93b39e23278eba1f21b87c473cc4f57d1f20a68f1721f03826b,0x993d971e4274406323ee0cf823c908808e4c927a6c749d6ba65d1a7b620113db49d5f869ed87a4efc3d6ba74fef23ea1e3c44000cf4260f677ede2f507f89fbd1cf619fa87fc19e868e867939874ccfd731e3a0e93b20f4ba1fe069eda4dc83d3a77c3d3fa1fd3b8749d264de87f073d444d68c9b0fd89725afae5c9993f3707,0x93f936cc9271d32ea4d883849935326c3da20d067d0bd275106033e8d5c3ae4ba20b075dd105093135e7326c4127326681586b1e4c27499baba208124eccd87b62070f2711fa0f25074ca2060f271be4d1d3f7c3a0023f01e4427c40a276d3b9e48440824ce7f899b9]) (by decide+kernel)
def s11_d_6:=(((((((s11d6_0++s11d6_1)++(s11d6_2++s11d6_3))++((s11d6_4++s11d6_5)++(s11d6_6++s11d6_7)))++(((s11d6_8++s11d6_9)++(s11d6_10++s11d6_11))++((s11d6_12++s11d6_13)++(s11d6_14++(s11d6_15++s11d6_16)))))++((((s11d6_17++s11d6_18)++(s11d6_19++s11d6_20))++((s11d6_21++s11d6_22)++(s11d6_23++(s11d6_24++s11d6_25))))++(((s11d6_26++s11d6_27)++(s11d6_28++s11d6_29))++((s11d6_30++s11d6_31)++(s11d6_32++(s11d6_33++s11d6_34))))))++(((((s11d6_35++s11d6_36)++(s11d6_37++s11d6_38))++((s11d6_39++s11d6_40)++(s11d6_41++(s11d6_42++s11d6_43))))++(((s11d6_44++s11d6_45)++(s11d6_46++s11d6_47))++((s11d6_48++s11d6_49)++(s11d6_50++(s11d6_51++s11d6_52)))))++((((s11d6_53++s11d6_54)++(s11d6_55++s11d6_56))++((s11d6_57++s11d6_58)++(s11d6_59++(s11d6_60++s11d6_61))))++(((s11d6_62++s11d6_63)++(s11d6_64++s11d6_65))++((s11d6_66++s11d6_67)++(s11d6_68++(s11d6_69++s11d6_70)))))))++((((((s11d6_71++s11d6_72)++(s11d6_73++s11d6_74))++((s11d6_75++s11d6_76)++(s11d6_77++s11d6_78)))++(((s11d6_79++s11d6_80)++(s11d6_81++s11d6_82))++((s11d6_83++s11d6_84)++(s11d6_85++(s11d6_86++s11d6_87)))))++((((s11d6_88++s11d6_89)++(s11d6_90++s11d6_91))++((s11d6_92++s11d6_93)++(s11d6_94++(s11d6_95++s11d6_96))))++(((s11d6_97++s11d6_98)++(s11d6_99++s11d6_100))++((s11d6_101++s11d6_102)++(s11d6_103++(s11d6_104++s11d6_105))))))++(((((s11d6_106++s11d6_107)++(s11d6_108++s11d6_109))++((s11d6_110++s11d6_111)++(s11d6_112++(s11d6_113++s11d6_114))))++(((s11d6_115++s11d6_116)++(s11d6_117++s11d6_118))++((s11d6_119++s11d6_120)++(s11d6_121++(s11d6_122++s11d6_123)))))++((((s11d6_124++s11d6_125)++(s11d6_126++s11d6_127))++((s11d6_128++s11d6_129)++(s11d6_130++(s11d6_131++s11d6_132))))++(((s11d6_133++s11d6_134)++(s11d6_135++s11d6_136))++((s11d6_137++s11d6_138)++(s11d6_139++(s11d6_140++s11d6_141))))))))
theorem s11_l_6:s11L6 s11_d_6:=(LA (LA (LA (LA (LA (LA (LA s11l6_0 s11l6_1) (LA s11l6_2 s11l6_3)) (LA (LA s11l6_4 s11l6_5) (LA s11l6_6 s11l6_7))) (LA (LA (LA s11l6_8 s11l6_9) (LA s11l6_10 s11l6_11)) (LA (LA s11l6_12 s11l6_13) (LA s11l6_14 (LA s11l6_15 s11l6_16))))) (LA (LA (LA (LA s11l6_17 s11l6_18) (LA s11l6_19 s11l6_20)) (LA (LA s11l6_21 s11l6_22) (LA s11l6_23 (LA s11l6_24 s11l6_25)))) (LA (LA (LA s11l6_26 s11l6_27) (LA s11l6_28 s11l6_29)) (LA (LA s11l6_30 s11l6_31) (LA s11l6_32 (LA s11l6_33 s11l6_34)))))) (LA (LA (LA (LA (LA s11l6_35 s11l6_36) (LA s11l6_37 s11l6_38)) (LA (LA s11l6_39 s11l6_40) (LA s11l6_41 (LA s11l6_42 s11l6_43)))) (LA (LA (LA s11l6_44 s11l6_45) (LA s11l6_46 s11l6_47)) (LA (LA s11l6_48 s11l6_49) (LA s11l6_50 (LA s11l6_51 s11l6_52))))) (LA (LA (LA (LA s11l6_53 s11l6_54) (LA s11l6_55 s11l6_56)) (LA (LA s11l6_57 s11l6_58) (LA s11l6_59 (LA s11l6_60 s11l6_61)))) (LA (LA (LA s11l6_62 s11l6_63) (LA s11l6_64 s11l6_65)) (LA (LA s11l6_66 s11l6_67) (LA s11l6_68 (LA s11l6_69 s11l6_70))))))) (LA (LA (LA (LA (LA (LA s11l6_71 s11l6_72) (LA s11l6_73 s11l6_74)) (LA (LA s11l6_75 s11l6_76) (LA s11l6_77 s11l6_78))) (LA (LA (LA s11l6_79 s11l6_80) (LA s11l6_81 s11l6_82)) (LA (LA s11l6_83 s11l6_84) (LA s11l6_85 (LA s11l6_86 s11l6_87))))) (LA (LA (LA (LA s11l6_88 s11l6_89) (LA s11l6_90 s11l6_91)) (LA (LA s11l6_92 s11l6_93) (LA s11l6_94 (LA s11l6_95 s11l6_96)))) (LA (LA (LA s11l6_97 s11l6_98) (LA s11l6_99 s11l6_100)) (LA (LA s11l6_101 s11l6_102) (LA s11l6_103 (LA s11l6_104 s11l6_105)))))) (LA (LA (LA (LA (LA s11l6_106 s11l6_107) (LA s11l6_108 s11l6_109)) (LA (LA s11l6_110 s11l6_111) (LA s11l6_112 (LA s11l6_113 s11l6_114)))) (LA (LA (LA s11l6_115 s11l6_116) (LA s11l6_117 s11l6_118)) (LA (LA s11l6_119 s11l6_120) (LA s11l6_121 (LA s11l6_122 s11l6_123))))) (LA (LA (LA (LA s11l6_124 s11l6_125) (LA s11l6_126 s11l6_127)) (LA (LA s11l6_128 s11l6_129) (LA s11l6_130 (LA s11l6_131 s11l6_132)))) (LA (LA (LA s11l6_133 s11l6_134) (LA s11l6_135 s11l6_136)) (LA (LA s11l6_137 s11l6_138) (LA s11l6_139 (LA s11l6_140 s11l6_141))))))))
def s11_x_6:=toC256 s11_d_6
abbrev s11L7:=LevelN true s11_T 7
theorem s11g7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s11_T 6 81 0x3fff 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s11_PM s11_QM s11_C16 s11_x_6 Wp hs=true):s11L7 Wp:=levelStep_fast (nx:=s11_x_6) hs s11_cfg s11_l_6 rfl h
def s11d7_0:=s11s 40 [0x20209ea09da145fbfb94bf7f6711b20c41480107268488819041fdfe92209f824fa24408511b20c414801072fc3212a8bd1a51f7bc594fdef0bd3f7dc30cfdf7bc083f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_0:s11L7 s11d7_0:=s11g7 (s11h 987 84 [0xa142856b5f7fe73ea50a5dcc56bed2d0a5a15ad6c2cb6afdfec56c2b5f6af15afb2cf4c59e96b2cf4c968554d0ad7df6b5a615ad6850a5a5c4ee63d8b0a5b0a643ae2b5acc592bf8590eba75c972fab7887edf696850a121224e47bff7caf1485938a5ad2f87865f4997f1b7bcd6b5ad6335f696858597c3eff243c9d6b5b47b,0xb50ada7d369f9412ea614a97fde3ccb9a737a57096c8f524163fe4c3c2dee4d8caedc568d4a5cf253bc70662ccd9b13aa75c914a45aae4c996b97508e8bfed96bba574bd7161413b7169bcdab2324a554b3956f712f2624cf95e09cd2402902a45af56b43aeadd64c742a3d64a17c6c65acbd9912adcb7f247f87e97496c7a15,0xb14b5ad696bed6b5aec949a9452a2574af98536e724fe9ff24ca934a95e256ab2cd7cc29a523aedb3fe480526949b56fe99f59a3f22d58e997cfc262735f316a9979332474d9e57a9e25549654cb299785744cf4a798732a4749f34ec9f1243a928a9fae7d344a48ccd631d2cd25a4523a168923a6c12d9a794902a472ae4af4,0x2a78af56c2f88d6b5adb5acea6be5d8b2d6b5a4d8f221604a5da4b5ae64f99f32b24fca4734dfa4e7fa50a4287b4cb5ad6b5af4ce994b4c2b4b5ccc5852d7ca32b766eca16142b9fe4a4a4a3910fef4b62be98aec4f68e50ad0a5a42b5b4c4bf8c99179f4c56b5ad6856ea456b584c574ae9ed6b5ad6b5ad6b5ad6b5a434b5b7,0xc56ca47348e9a792f995b4be39c56b5ade63c2b2f262604d892014ae533963f3395365e4878524d69619fe4b2b64c294ea36e7a5e4f624a28ad6cef1429e2b5ad66eb5a898923a6bb8a1ed6b5acf4ad6da4bd5bd287b1575eb8ac9cae96b78a10f15ae7f8cf24acd2b3eb2296b5ad6132f2b2324a50af2cf62ee74c912aaa291,0xa882a64a99aa8caa82a10a99ab3cb1e3a665b6c86b5d88e992db496bb4d5ad6850a14b4c2b59797d25a298aa8daa7e8dab0ca2850b1a97723de466cb0964bcbb12c5456b5ad0c55a83556b5b799d3de48a54822b4576b5ad63aec56b3dd56b4f7a8ae2354bd2d6bc9d4ee67e5b4df9e522bb3b14eb53b156850a1493ad6735ae,0x5ad2f38ad6b6e277315a1615b0a0eab5a897d39e4a754632f64829d2]) (by decide+kernel)
def s11d7_1:=s11s 40 [0x620a4008397e402657a8320bcc09f81130e068a067a054afcb23df04889152344408ada7f2412a8e3df25711c2420a8e120e34686749238482bd1c25591c24c91a6049203f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_1:s11L7 s11d7_1:=s11g7 (s11h 1278 196 [0x51c4ff0a3405780a340a300a2c0a285fe1360135811d011200a8014480a700da8ffc1b30130011c013007ab3850e050c050a5ff0a0c0a085cdda0a044c95e1400cc13f89b5c27e13cff09b859c24902320218020e01fb01e301bc01bb1373bc1e33b09f417db5e0ca80c40817912054c05480fdb056c09f004bc046c09ec18f,0xb0c15a9d856872bd0566056420ac40ac060abce0ab80ab40ab00aac0aa80aa40aa00a9c0a980a3009900a2c0980096c092808cc0864083c0a940a900a8c07d0079006f4069c065806240a880a840a800a7c05c0055004700534eb7614f0829d029c029b1053405320530051404c6052e052c052a05280526052405220520051e,0x5a86b85a6270b4805700a300a2c17c1a81bb0b447783ca17f0b4005cc0b3c770b380b340b300b2c0b280b240b20370b1c0b180b140b100b0c0b080b040b000afc0af80a300a2c0a28098808ec089407f006f805e8055404c4047404c41770af4415e082bb02ba10572029a0514057004f604c403a2760cd808980b9015b8c15,0x99008f0099036e178082ef3b0bb80bb40bb00bac0ba80ba40ba009ec0994057005340a3405b005ac0b9c07c807c40b980b940b900b8c0b880b840b800b7c0b780b740b700b6c0b6809840970092c08d00868084007f807f40794070006fc06a0065c062805f005ec055c05580474098c657b05b205b02ec2d70dd5c2d6105aa,0x268023e022a031c02680a4186018581850184890498046a0436042203cc038237b833003162e056004cc047805781b757f061024ddb060e2660c1860c140c104c1818c18101809c15c01371c180017f817f017e817e017d817d017c882f802f73385ec05ea05e805e605e405e20580057e057c051a04dc36132811e011300998,0xc8c0c880c840c800c7c4c0c801890188817901610147813800c380c3010b809a809a818f018e818e018d810e881ff01e701c301a91875da063405f405801d031e3023e063406320630062e062c20c54418a08313383100312031102f102c1028e026f1206400c400c3c0ae40c3809980934089c087041869d8456033203180,0x78b831002f402c4029102720137012001370433e1067a77ffc31a0310033b029b033a02e802410240033903380337024f020101e901c501ab03360335172ec3340333033203310330032f02f302c302900271024e01360136032e032d17063404562ed7695e19601958195019481940193810000f400e200d50bb0c980c940c9,0x1a801a781a701a0019f818a0189817b017a81638162814a0149013a013981a681a601a581348904a020848080c07ac071c06b4ec34a017f0162013901220121013901210474c82c602931b0d240d200cf5d82700270068e3040403d4038c035802fc02c20240032072bd761a301a289068830686068420d0441a0019f8198019,0x35d035c01a10174035b013c36482780a4c82ca02971b04ec04ec0d400d680d645d84ba06b006ae06ac06aa0682066406620640063e270c540be00bdc0b240b200a580a5409d8dfe129011e811b0114010f010a010280f680e480d7809d009d01aa095e1a81d86a620d480d44412888213020401ec01c801ae15e0c000b180910,0xf009f01be01bd81bd01bc81bc01bb81bb0bb0dd45d86e806e606d206d422954356037203710370036f031d0316030902dc02a70283036e036d013d013d036c036b0368036a1761b481b408355106a420d384c82db02da02cb02a602823827702e80367036603650364036303621826602530229021f01f603610360035f035e0,0xc01cb81cb01ca8bb0e500e4c0e480e44050005000e400e3c0df40da041ac083531069e20cdc0ccc4c18b8185016f816f01660154814297fc278013f1bf827e0871c20e34ec38c037c0368107160714071205360710070e070c05723070a07080706039a07040702070003ac02ce06fe06fc06fa22794357105ba05503612a009,0xc02990287027a0256023e0237022a02220216020701ef01cb01b10142014203a503a403a33b0e3c0dac5d868e0684063c0630061605f205c2059a05560530050c1ff41d101d081d001cf81cf01ce8af09a409540854081807b8072806c00e700e6c0e680e6406080604059405900504d9209180a080918219e9905c00554361c,0x80d000cd80ea80e89effbfd8e9982e502b71bec2580145014503bb03ba120ee44c1dc01db81db09076a0768260ecc0ec80ec40ec04172015b0daec25703af03ae03ad03ac01440144126417181568d82860286074a2ec3ab03aa03a903a803a703a60390037e0373036c034303380334032c032538319030c02fa02e202ce02a,0x207b0307ae20f58e5cc83d5393aed07a86b87a607a4079e07a207a04ff677879e0600079c0bed879a77caf0f30483cb193879420f240f200f1c41e31c1e29c1e2015201e18ef0efc05700f0817c3bc03c103c003bf03be03bd03bc3b41d281b48c1be1caf0d40481901b831a27f82bc04c804c602b8029a057004f62082c4115,0x1f401f081ed018001fc80ae00de81e881e801df01de80ea9d0fe00fdc0fd80fc00fbc0fd40fd00fccd787e46b87e25b87e03b87de375e1f001ec89b0ef0074407500fb88f41f681f6083eb183ea183e903e81983e7183e603e51a1e69effcc3e43b1cf41f181f101f081f00933257aec3df03de03271307ba07b807b607b407b,0x826082408220814081207fa07e007d2708206b881e4787e0743fd040e040d3dc3e303dc107a420f040f00068053fd82a4040c2dd72102c102810240ff00fbc687c407b6079e077e03362420406e203820302029c20202019d0ff08f0fbc0678771008420082001c1ff8c1ff01fe0ee1fe96e1fe81fe01fa81fa01f981fd81fd0,0]) (by decide+kernel)
def s11d7_2:=s11s 40 [0x13b428bf7f7297efece2364188290020e4d09117eff432085fea5eb3e91067b468374823840b1d1a171208e101e546827482384172351882384028d3f049f448810a2360997f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_2:s11L7 s11d7_2:=s11g7 (s11h 1158 1044 [0xa92d6ccb42b96daf5ae14a3f275e61d321d85370a7f71666df64a2db6956b5a8f5a16d78ca8c557f1597f6aec9c9b9512ba5ccce99f3766f4902a926ea684df92f5533e9314b2286474cbe7e131499295ae9692bacca65942a8567534b2ca573eb313723735a4ee624d39835531e2a26fc26d3432b25228e5360cd097a55e751,0x956b5ad6b5ad1ba5af465149df8f5657f0a4ddf08d9859698597c02b9526ac80dc0b72655ad69dd6b9332a77c515d8d68567f1587ed16161ec795eb4bd714e2b5ad6c24bfb19142b5cbe336b7a4fb15ad6b71545c651c254566b5af3fe98bd42c2be15ae3ffe158579b2f69315af44e52a2856bfb54275fc56624ccb7b992e40,0xad72ec56b5ad3f1d30f90ab805b3269ad66e494aa602f90a2c296969be9aa5a5abab0a14b4c93a165324caf98a3016c5a4b6a4b5aceb5ad2629874c95d98536b8a70fca356ec65feb78fbad0a5d7fed554ff6b77314572d7cb95c75c5aa3f01745aca66c2f32ab8b51e7d47b1e59d2d69a53cae12452b6db7015ce139ffa35e4,0x4d753a14fe5ec11712d0a142b580b80a452a54f1922949953394df53f547b2cf4cc2976b9366f2ae48699214cb9264d9bca935690aec5696b57a4b5d8e85602d808b03a75d5856b58e9850b0b212d54664f6c29fad691afc6bf528a679a66e6ce9ed25f29b4bf9afc4ab4b6a57aed605003485211d4792dd52615da15a165cd5,0x98ad245532aa64cd29cd3c649352514b053014f1540d50454917b04cc12bd4bf5ac944fe5148552d2d64e411810b0a4854411e057db36533d727d490ca5129c6a7229ecabb04609fe811e0bf944aaa6513c943f6da8568596c2b04702c5459602e0131045c6392d3e63b51f525ffda5f6d7e3504700fcfe56ec9db3e27da5359,0x68941281260fd1242292aa4fa81f02cb9537d4e0547154b55315bdecd4128056875e3f473565478eb95c5575478e4905458ab68caa34a917f5d87fd9ab7b16b208d1025c48240264bac96aa6e2a34aa42a046840900b9350aed6b201530b0904648e579cae4dbf3c24b0535d515550d4119056b5ad6b5ad6b5ad6b5ad6b04cc3,0x25592e457aa34553655cbb5dbe2b56b89969e7b2fa69ce89e32dd2825272cffe49c52b14b7547c29f2a93455955beb7068004a44c2c2d0174292099808f0271af6207502b5b69d329dc7de4a453154c654b152d5ffd50b265a160174490c543543f1d765fdadd8f0abaf5c56996138fc5a7c9ba8a70a08e1d8a79512ee684da9,0x12442ba4a09683a62d153327638d50f552157c5ec5412d050f629a29644ac824015aa32e4a154782abead04b05d8c744653ca992812c1122a3a37954354985325b2e2d959276aed72244cb53ad51a556957e504ac5ad3f29a5132127a52cc4904ac04a8040c12f9534d453fd53955b1412a062850ec9fad2813d2532e48c8563,0x1324cb5565322695725c9b5355769356b58e99c4be9a]) (by decide+kernel)
def s11d7_3:=s11s 40 [0x5c8c04234697efdc620a5fbf700839342443fbfd10193f049f448810a2364188290020e5f88d4bd3c3050603023d026601a2819e8152bf2c8f7c12224548d11011013d7f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_3:s11L7 s11d7_3:=s11g7 (s11h 1405 1142 [0x242ef085dd1a2ee02ed8985da05d91bf8ba20bb026175c5d8ae20ae0676a2eb02ea82ea09a26d025782da73a5174c1748174017445db7f174016f416c842d682d102e782e702e682e602e59c2b7829a82a582e50462e76a5e851604f9384f01095c0b684c305c905c810b8e0b8c0b8a734fa5ce94bd30adc25c9936239e86bb,0xb0a19e985f9170bf00bee0aee0aea676abb425902d8bec268bea0be8674a2f982f902ef82e802ba029b0472e76a19eb84db04b105bca20b9d28be2217c0617bc01801740617b817b4164c17b017ac17a86ec5e9054305e805e705e6185e510bc81e9178c178817844d61780177c16f815cc15c8ced45260517109600b79d280c,0xc040be60bc00bb20ba60b800b6e0b660b600b4e0b22215e4ced59214641424427e027989c4dd04c804b4051cb891e74a0311d8be40ba42ec5bf05ab05a6059d059005880601060005ff05fe057805760552055105410540053708f5ced7595149c146013b813981370131c12cc125c1472e26448bfa0bf80bf60bf41acb9d2e,0x4e30d93fc61a1de30a96faf15c6580550c3221860185c18581854af146140613052e052e3b2f42e10857d3395ed70a36212dc12206f395184818444c3080ccd4c307890c1c0c1a26170418305c305830502be19d2aed27146818244d1820181c425b02439d9d2b0af60af4676a84b505bce94062132618185d8c0a2181068c06,0x1908190419002cf4cc95ebb4c31f831f031e831e031d831d031c831c031b8c86360635063407618cc618c818c418c018bc18b8618a80170e61d33243169c9d2fe9462c27fafca31581fb63151d8c52218a06189c643131c3128312031083118bb643111ae9d00b409a03bd5bc62103f6f68620061f1861e3b578c3a2ba1870d7,0x3b8cc82198c1988e198461980197c77197c19646c658065e065d0646053006410638065c065b062f062e06212bc5e8cb40cb20cb02195cd74ee852f10cac26190018dc43118d1850184c0fd2719547f2195419506194c64329032883280c3278cc3270c326832602518325832503248324032383230d8c8a0c880c54763a190c,0xc660c4c0c322e7d0cec0cc40cf670cf40cf20e9867806770df8cec219d8199c19d46c64d05330632134618130ce80ce60cda214c84321831d031888625062406170616390ce472ea19c4b74a7f80b425c8670066f066e066d065f1b191c14c4190818e418c04d18544866c0dc66b066a06693866806673a32f8d89460ccc0cca,0x869010d1e0d1c21a341290c39468c068b068a0689068805393385ec6870686068532651a108b2bb433803301c329029b831b031a831483100c9866f065a06510650053606340628061f199fe1a0c19881a08199c1a041a001d0cf8219b819fc19f8193c4867d18535130c7c32e4863f38627061e1867c0676064e0534170c760,0x68631d513a4436209970d860d840d820d8021afcec6be06bd06bc06bb06ba06b906b806b704a62f551ad81ad41ad01a201a201d0d6621ac81ac41ac01abc1ab81ab41ab01aac1aa81aa41aa01a9c1a981a942f435203518351035083500252834f834f034e834e034d834d034c834c034b834b0bb1a541a50e4349834903488,0x6d506e906e806e732a5ec6e60698062e06990698068a06463ac2f8dca0c6e41b1b8c1b881b841b801b7c1b781b741b701b6c1b681b641b608f1b5cb5d5a3668365836b036a8bb1b5061b4c1b481b441b401b3c1b381b341b301b2c49b8f8b3922b2643651d8d920d90094e5d0a363836303628344834499baa436189868606c3,0x1c441c401c3c1c381b141ad01c341c301c2c1c281a6418bc1a2814e8cd97a87093b1c20571c1c1c18d71c146b78e0821c0c0f1c081c041c001bfc1bf82fe254190aac896c15ca9406710dfa0df80df60df40df20df00dee0dec0dea0de80dd40d9821bb01b381bcc1bc81bc412a0b0546f006ef06ee06ed06ec06eb06ea06d60,0xe7a21cf01cec1ce81ce41ce0e1cdc1cd862fd4bfe42adc8972a5a695dc735073406ea073306cb3b1cc8c8547310730072f072e10e5a21cb01cac439503948394039383930c39283920391839103908390038f838f038e838e025483890870b00683b1c6c1c681c641c601c5c1c581c541bb41b3c1bac1c501c4c12a41c481c2c,0x84f71d801d7c1d781d741d701d6c1d685ca44aa28a51d641d001cfc1bb41bb01bac1b341a6c434589bb75d8eb00eae0eac0eaa0ea80e660d9a0e680dd864ca29c0cef1d4c18ea4278ea20ea00e9e0e9c0e9a0e980e960e940e920e900e8e0e8c21d141d101d0ca694742074138740073f06ea06cb069a0630069a06473873e10,0xd3a0d380d180d380c90478a78666b1672451e281e241e201e1c1e181e141e101e0c1e081e041e001dfc1df81df41df01dec1de812ac1de41de01ddc1dd81b181ad41a6c18c41a2c14eccd5521dd4f71dd01dcc1dc843b883b803b783b703b6839a8376837583b603b596ed2f8ed421da461da01d9c1d981d941d901d8c1d881d,0x770759137603d803682f97f12686d78d8e0d6c0d3a0d180f500c922122c4b325cd143f6e46a3d391e3d303d283d2031e8c1e881e841e801e7c1e781e741e701e6c1e681e641e601e5c1e58e1e541e501e3412681e2c68f260f240f220eec0e820e200dde0e1c243c80c3c78ed28f1c0f1a0d9e0d9c0eec763c60399990a8f160,0xf920f900f8e0f8c0f8a0f8817f1ee8c8547c307c207c107c007bf07be07bd32751ef0ca147bb078e1d951eec76d47ba0793079207910778070b06e907b906e7069e30e51a781928e8f700f6e0f6c0f6a0f680f660f640f620f600f5e0f5c0f5a0f580f560eee0eb20e840e220de00e1e0ddc261ebd5d987aa136b8f5227697c7,0xfe20fe00fde0c7ee07ed07ec07eb07ea07e907e807e707e607e507e407e307e207e110fc00fbe0fbc0f7409340f1634779071204a5069f04a4069f064b1dc7dd10fb8763ed83ed03ec83ec03eb83eb03ea9912e54a3dd0764f48fa80f500f160e620e600fa63763e9087d107d007cf10f9c0f9a0f980f960f940]) (by decide+kernel)
def s11d7_4:=s11s 40 [0x24d0200c3815500d140cf43313f88081471ef88988e080e5470406da342c2211a0935fbf70a95f964fbd77eef7c12225fbf754bf7eed110209ea09da1449487084364704247f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_4:s11L7 s11d7_4:=s11g7 (s11h 1125 1336 [0x427202417c6d71bb5d565f4b17dc5a4d69559fe40411da900e5b900c100a10087b90061004100210000ffe0ffc0ffa0ff80ff60ff40ff20ff00fee0fec0fea0fe80fc00fbe0fbc526a3dd94aa8f1a0ef40e880e280de40e260d400d1a0d400c9830a7c7d2a987f3187f2006e07a8078d07332dfb1b3c1b381de8f9147bb3e051,0x38a8bb4417841704168416041583ea84150414841403c78c41384130412839b0412041184110369835083190350832693e48210820081f081e081d081c081b081a0819081808170816081508140813081208110810080f12c51d141d0c1bcc1bc41b5c1b201adc1a341e3814fc14f4fa17ea54880e3dd5c80d1101810166b901,0xeae7aea42808029084f084e084d1102460aad1df41c5c1a8c1a8c21304884b084a08490848084708460845084408431764210802f08410840083f083e083d083c083b083a083908380837082f0830081108c5c7d47ac077c071606a206a21106c220d4441a097106610641062105c220c020401fd0203cca547ab07941a3bd8,0x719087508740873087208710870086f086e176b886d086c110d6221a844348886808671310cc10ca10c810c610c410c210c0109a105c10280fea1026116b7728f5c0f2a0f5a0efc0e300d920d700d480c660d480c9c10be22178ec85d11086105c10b810b610b40f9e10b210b010ae0fe4310ac10aa10a80e0c10a610a410a2,0x42230222c222821fc220022242220206022569151ec01d6c1d181bd41b60221c5d8d4a0d4c0d4a22218444288884124e44184410440843f04400bb21fc21f84430041b840b8452d24a3d783ad037a03ab843e843e0369890c9e70d0c0d82067ae440b16c28c780071a13643d843d043c843c043b843b0bb2f4cc40a96eab477f,0x4022a44454088a718896087e188a606c339114a0e0c11480e6c764518361845104508450044f843103fb83f103df03cb8353844f044e8802e089c089b089a0899086111032110b4828f620eb80e8e0dec0db20d4e71130112e112c112a11281126112417a224422401fd81f841ef41e585d8d4c2e223c42fc88e170d8617a223,0x18418840e03fc042a8fc651aa3df83da03cc03b003af03a503a4037d037c036e036d045b045a8354831a83470355835483478347032902a01ea2967aec81b0865a3947b3075f074906f906db08b408b310d547222c84458888b01115e115c2622b422b022ac22a8226421f8206821d68f51ec81d741bdc1aa018d01aa0194419,0x314e231022b0226c2268222c2228220c2194213820e820cc20741fec21147e628c51f081ed41e6c1d881d841d2c1bf01bec1b741ab01ab0230c230823042300ec8bf08be176432041903fd03f283e083cd045e845e0355831b034782a09e9a867aec7f907e407c0079908bb06aa08ba08b908b808b708ab08aa0882088117643,0xac22354446a1c46884698469090d8611a21188117c116e115a1122111822340ec8960866083b07fd07e807c4079d07f208cf08ce078f0781071c06ca06bf06ae0690068606c106ae065310ff80fce0f860f380d5a11822ec8cd126440f041ad16a3db03b183a6037e836f03568d91802446604658bb232823242320231c23182,0x83f503e303cf83c1838f035803580b88d7089617647384730bb4af231823942390238c238823841d941d381bfc1b805d91c011be11bc261b0c234c234823141af81af423742370236c23681ff81fa41f141e781e081c74221c1abc1abc22e022344c3aec83c08d908d80764074d06fe06df06c0121b0861a40235c1508f49511,0x5d0c3b383a8038083710348836182a19e8af2bd76911f211f011ee3223d8447a847a047484740b88d108c908bf08b9080007eb07c707a00784071f06b1069106b1065408f3111e476478846b8468847803e7847783ea84510450847704640457843403b303a7838003708b9764768476047584750474847404638457043383ff,0x895e47f846084601d91623110a76886a1106a2bc7690752070306e4069308ff05453cf523d423d023542350488b0111087647f046084600434841a0401840083f703f603e503e403d183d0847e847e03c303b403a883908381037183590349834903590349032a82a21e82a67aec80207ed07c907a208fb08fa07850720075c4,0x3424304890b090a0909090812241c2418241424105d90d812061204103e104b4128f6e0f120e5a2e499100c0fe20f9a0f4c0f100e463647f8bb24042400232823d823ac23a8237c23784e46b0459044f844e044904470443043584278420841b0402840203f803f783e603e583d283d203c383b503a983910382037283598359,0x500d9e0d9c0d980e6a0e680e660c540c5476494089271892619124a712401248124612442ed912426ba752f924017f402b86428bed247cec91e1123a3123876891b35d392344bfa1ada8b33afb8a48c82f922422460448b9a1a922c122a1228122612247619ebb21b4208020568151ee01e281cb85c91222262440243c243824,0x3b23944c49804978497049684960495849504949caf23fc486c31b88d711182118010fe2225844178884329451e382ffedafb8bf2280dc0f]) (by decide+kernel)
def s11d7_5:=s11s 40 [0xa24a4388d97efdc620a5fbf70083934244443320c8628d0638647030f3a342b2191c0c29a8d4820d591a7841828d3f049f448810a2364188290020e5f8608f5e89a8fa16bf]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_5:s11L7 s11d7_5:=s11g7 (s11h 1194 2353 [0x2aa36e2b5ecccc9f94ae3c2bd75f5e71e4e568a53bcdd34ae9a35535950e624a2fed09900794774ae97ae2c2337709dbad66d379ac849b956f3f29e4057046c015c01bd21c5875574af97b2fa7a2b59b4c57af1d71b717716c94a17f5e5a4f4c28a9ad65f1518fe64b1d850ad0b24b6f1353d37c28f62c2caf142b5f6b9e996b,0xd4d573ff9764e4bca79592de4bc52f54ba5ab37e52ccc4ad971299f598a4913f2b7b25ea4c9f4b4a6e4a6251479f84c4e689ca89f9ad5cf3a94c6fa9baa33a6c4a149af95cfa4c4d48ccdbc97a892a12cc9b329966fc26b23228a54cb394c94aa6d594cb42d379949412df0eb8c79e9e9295f2a5ff7672ee6985a6563c83ea5,0xac3fe5ad2d6b43cae297ae29c79df13b787f2761e702b5ad61fc8b0bfc9fe17f0bdcd71a50a8810a80105701034815601524152005b005ac0348e8ad6b487856c4bb1aec8a5315b519bed50aa808a8c02e07606882ab82ab02a380b500688b5afa042013d71442ff02fe166d3ec0d6f3515a8f10c403405a10d86ac43910a133,0x98a374bf097695421489dc16f016e195fc29377c23576165a61d75a76ec09400831ded6f5a0fc436122fed05cc17715ad6ba9a26d7455e15681564152805b40350142c2cb5ebad0f40bd0af44a3c2528252020b89da0350118ad6eeb369a81221b0ded0d73350c00813cea8ad5b8aaa01a62d617f817f00ac02bb5a140bc9c92,0xb25ad2615ad0a15db0ffaa24e28dd959dabcb28abc01ac738a29a2699bbb04e792814a85e9579555a5b695ebbfa55685214855d0475624985498576850ad9770ae5d8ad6b5fc0a3a615af79515705df12d4d745997242a918bbcaad969770aa2a580ba03a5e8eac290ad30ab601aa2e429dcfb9df97d75496be15ad6b5ad773c,0x1ae0e98d853654b4c1959a5a5aa96ca94ff5d87f922f762bf2d454e3c354c0bf027509259c920cc05a288762f2d5786ab97215dad7ca615afc4515345554fcae5dd33d376418b0ad510e8f1152e48521d92ce3a1580ed37d92f55725c93264290abe3264bec97aa3a65da15b2ee15a5ad5e3aed25a118b4ed9454c0175074a32,0x12941290105c4ec465c056852d0ad6cb5ad65a46310bca39572b43d88ac60a9e02ec01b2289ea997d33e724ee915916a50a956a70a887a1d8b9e2fb0bf3ab70b0b2f5d6b615ad65318c015b6d315501151805c0ec51c5f117c55f4d50ac401b0241e6e5a4c69a33fc2afbda41c103f9043c3275f0d456875c63106301478ac20,0x536a45660550017700dc1b8c92ea5aa998a66aa2ca8ba887c2f65469b068b0bd0a5c2862f224c591b74b421f03aec08b396b89bd97d2adc69b068b056500db2dc90ca55a95aa7d29f6be8aa1618b848e1538943f1d773ff96b5adb4b6aa2ff8ac2b2006d0869f4e764fe92255dc1e60f356f94bfe28a1615ad9631783170b65b,0xa4050b08c642295ea915b2ec417e056c2853b515ae659f99f235182b582b5042a922a8235122568d460aed0a58c6421e5ad308c663ccb4c6915d8d440ad20ad00ad715ca5aa98ea10d88aa887e0d440ac66c3f37f2bb18cc15a7915f2dea35082b3806e8275025ebcc92ea89f56e084442d5a8df55a15f74d2a35085e996bf7a,0x16b5ac94a5963386486523959951a9015b003782f459296eab8d55639d424c13451100ab946]) (by decide+kernel)
def s11d7_6:=s11s 40 [0x38af6c8310520041c7f89a13d049f188290020e5fc41075e9248fe83f7dc3dcfdf70b33f7ec46cfdfb0bb00d140cf5fbf70a95f964fbd77eef7c12225fbf754bf7eed110209ea09d867f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_6:s11L7 s11d7_6:=s11g7 (s11h 996 2790 [0xa4353885720b451d202aa3297a65ae36579271d77cb15c4146152e558156f51a985d8ac634172e84d8923149651a981a9415c01a0413dd430913c511041a9414863412212b648b55a65c98ea53ad456f00df17233d52e5dae3d553a595979264b74a42b71c990d4151cf4cbb14290f24c996c94b64c90ada32ed326a7aa92d2e,0x70946ab06a9068f068e162bb02a880c0807085fa996a8f754c3a0090490a549d430b14f55bd44433a4651aa41a3864c992d724f2ad21aa8662f14575193265da484aa9ca970ac74d8249b56f146a8057400e0033d27641d430a14c51108a0946a8050f63c247a8ee91a4433d4e48ae6184a91e55995b1a9c15d88e8dcac324aa,0x10af47224aabaa618d41cf59d77d932b2724ecad9893366a4ed9e7252a94cac35602bc8c8d3539151e4a7dab2489aa5ca1860ac2aeca222086ac063606353b5dcba6acad62bc02a900c100710682b206bd80480a54aa1aae4ac22c94a35583478908aee2665da54ab92f0d543ce268dca65da532a84e89dd3c24a1528d4af54b,0xd84ad3cb7db213cf4dcb5f7ccaf14993259e7a6e59a914f22b5ad6bed90a43b17a6e5afbe4279ebb96b5f717ae4eb5adbdb213cf4dcb5f6c8573d2d6b597a6e5ad6bec75db49489054857d1933261d232aaf2967a5b264cbb874b65db194b445aa42be0c99970e969224aabaa5c2bd892e55d95b1ab418d815da5ca4a45486ad,0x9de86564ad98d31e55496ee9df295c4dd0eb8a7eace3fe75e5356ee95d856ba76119bb84edd6d379909593956f2f2bb7228250cba97731e644e29c73d1299cd7af5ae9edc5dc5e6ba9a17f5fd346e59acb6950a5b766f4a912dae3d30ad63aee5afb578e9874b5967a62f4c990a4dcb5f63c2c9874cb5d96b5b7db2bc52e4e92,0x2b3512228300e202b09a2959592d29e6a4a79973d1583120adca35a0c2f88c50c78ad63700be1583542dabc9f4d69856930adb142c3cb5a4d8ca4d44c7887408eb96b5dae19b4fe65e594b398b31a52bc6a4d99cd3ae4566d3e99893d28e54be9e53296e5ccc9b336a79cf49f743ae29e3cb4f727a6530db8ae15c4c949893b2,0x2bb5b4c4acaa99f39a50a615b350a15b34be39c50a158eca70ac5070200056b2b25a5d4dd9c32472e192156ddad51ad44c2b49857c931d9af2725a483160b3bc4629e2856b709474e16b07a06ad692644cb9f132e77cbbb0f6cb5a4c2b68a142c26245dc894c0b5bc50878f3762856b4b5a6e15b3aa37f8]) (by decide+kernel)
def s11d7_7:=s11s 40 [0x310520041da10d5416083d306ee3f049f448810a2364188290020e5fe80df5ec402fe044415181b11fc417946bc216288093ee4408b46824511144408e4409f468304fefbe2147f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_7:s11L7 s11d7_7:=s11g7 (s11h 949 3094 [0x1817f24574e453086882d6b2126e604924a0500425b49b91e3232a50a15a62d28e554a792fa7c491cad46fd3169472bb02a4665dc95928a9e851ae4427f0981850184173418f16b584f66ce48550c9c14b3931a722462a143ef14296ff2ad2114205a79793867c4a4eaa8d700afc0306215ad6930a148508e841805265da14b6,0xaec463f3e624f28920aaeb5f3d75cdda15dcaf14b66dc9678133e6b4ab53f67fc946a5b2f295acc154a4354c35e035d8bb86c2045810191056335d8ef6a272564b79e9256ae995974a852b8d452a9a3b299768474b642985b90a4b3462525b2142b4841820ccc99d39a48a52794a057f946ba0580057f01870186173e9419484,0x58301933b2328245e4cc9ab3ee49052b94c956399199597bc54565048e97cbd914240cb050a66cd695ba5be4922a5ca994bcb4bb2994914af5dad9813527d491ea5ba990a850e08a9a53629db3e648e52414b6531d4c958a962b51af81af4160806484af165d8b3e92494b0255950a2b2614530efaab5909592f2634904a5da,0x5c7b2d6a72b257aefdb518fc0c9c02802d1521548d4e753a1792c26930e99921e4ecc2c2b5a695acecb7df2bc5222986e29a5914c21428564a44ec8ad6b5f696858a6cbee48793ad6b6f696c3caf1482431ba26b5ad6824310ad7d919412f666cd59f7248295ca64aa57aec52694ae55f5673cee9e53ee49052b94c958bd46c4,0x8d95512da64c848623615873d2d93cb594db528cb56169bcc849a93d3ee2875c53c7979eecfdd4054925389733066bca9d2cbb75c2b999392f295c4dc50eb8a7eace3fe66e9ca9c963294f94f65ab774aec2b5d3b08cddc276eb69bcfa6b3d556fe44949394f2a2574c59e894ce6bd7ad74f6e2ee2b3d79dca9924a6c194c25b,0x146c5120fe8a1428589c8e021b9c25504838c28913ac4f157d55ad26b35a4ae85853b40a2d028ca95d1508766bad6c86a3c6e23a6c0d606e5a990a165cc96aadcab4be4cb5da578a65ad6b4b6a578ebb5a615a5ad97713e9989412ae564b997532a6b4867a65da4b4ae48a624cd59449ab1e7a5b2e6f288c5691352433d32ed6,0xb5bce265a544f1966d5adf51b1859d5b8ece39967f210111a44ec196566d473d396aa25ca52d20cc02985330f72d6be9a09d32c9ab21a7bba991d406338fa83d43e9663d5935428521429bd5a9b7ca7244a70530a661e6a1485372ce6daaac26d92af27b3b72c2aa15832c30ab1]) (by decide+kernel)
def s11d7_8:=s11s 40 [0x4a47238388551dfbf71c311bfbfb1481464388951a84439a050891021446c8310520041c2fa8448810a2364188290020e17b43d90602088410f825302b63f2c8093e510e686f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_8:s11L7 s11d7_8:=s11g7 (s11h 1091 1261 [0x266353c63538ee48d4d3939a981a961a941a921a901a8e1a8c1a8a1a8832bcd4311a841a821a801a7e1a7c1a7a1a787669d08d390d320d230d15074682867f867c06790bb49931a761a701a621a441a281174141e34ea269d88d370d300d210d130a5706c9058435954682067b860609875db1a742634d834bc3480344828381,0x8bb35f035ec35e835e435e035dc35d84bb8d750bf8d7438d730d720d710d700d6f1bed5e91adc72748d6d0d6c0d4b0d6b0d6a0d501befb57b235a4d74fdcaf35a01d8d6718d660d650d530d640d470d630d620d610d600d5f0d5e1bed95e6ae88d5c18d5b18d5a0d590d580d573b923558e4e6aa86aa06a986a906a886a80ded,0x1ae21ac02356469a801a7e24f37e364446c81ae6c789fa6c60d9aa6269b1c1b1a3ba5dcb5d3b31b183bb079b18366c306c586c506c086bb86c486c406a386c386b806b786af86af06ac06ab869f069e9d2f46c31af4aec9f5d3ba46c2898d800d76134d3c0d5012361051fc19e8d830d820d810d800b3d3257a46bf86bf06be,0xf4c993265afe0cf46be86ba86b406ae86a78cbb48d9d0d9c0746cd899266e7e39e991b341b3225c3a36606357035385ef2cf46bd06ba06b386ad86a19cbb5c6cb83a36584c5e998dfa64d9b2a31ae61acc269a840e8d94192f7364848d830d790d720d6111ab41a825ba65cc93f2eb5ba352c364c4b8bd371b241b1871b041af,0x7ea3f9264cf4cc99236b036ac64cfa61d3262f46d506d49cd9eb9fb0e7a65ef4c59e9b9726cda81973e9875cb9366d38c59e992646fd8bd1b4c267af75c9993f2e8ecbdd2e4991b4c1b443719e93cdd1b4a2369057368c4fd36886d2374f5dcb5d3b2368837646d10d9b3e1b421b40567a0fe8eb5e8d9f197324fc8dd236784c,0x5e6c28685068405cd85bd04bf84bf1ca28cac172a1f974a63298ebcaa81c6479b8e1b8c30be6e288dc40dc30d070dc20ba50dc1121ccce36d836d0370036fc58eaf1b7c6bcdbd0dbc0dbb0dba0db90db80db70db618db50db40d090b79134b9545d2a36c86e3d3236ccd75c91b642e36c442f9b601b5e1b5c1b5a010e2188c68,0x86f406f686f61c6f59ae6f516e6f48ee6f4068589972379c6d79bcc1bca261ccc4dc75793537248fe3790378c3788378463780377c377837743770376c63768ecdd9395e6ec06eb88dd60dd535cdd4139ba64ff37484b9458d9672537443740373c37383734373036e036dc36d4372c3728372445fcdc83be55406e07a70d9e3,0x1c1e1c1c1c0224686066385ce05bd84a403658d9bd01b681c1a1c180ce0b0e0a0e090e0818e070e000dff05f779c0c1c0a34e040e030e0211c023670006ff86ff06fe86fe06fd87faea8a9dcdb50dfa10be337e437e037dc37d837d437d051e6f98d48df20df10b054c6f38a3cb952e94df00def0dca27c46a46e49c6f706f4,0x718871807178717070089a716871607158715070706fd84a483668adcdb70e290e280e070df41479c4e71c4c1c4a1c481c461c44238843880383837f037ec3860385c38586e2db02e7418c01b3049df5356579c3e3bd8e1e18e1d0e1c131c366b9c341c32276b79c301c2e0be70b0917f6ef6a70a8ee91c281c261c241c221c2,0xd41b7228f391ce472307228722091c861c841c821c801c1c1bf81bf61c781c761c7a3316da173e218c461b3c1b388ff4e5b797d98e3f136b9c7c2742f9c7a35bce3c0e3b2de7fa7c54e3a170e8e390e380e370e360dfc0e01121a343433202e782df03f974f56960a6f486dc06db071a871a0c6fa8716871602fcbe71987191c,0x171cb81cb61cb41cb23672c072b8d38d8383c39583954401f8939ca81c941ca831c981c9636715071b06fe8707872985d291e68705d006f886dd072907288c931ca02393c3938625281b4c6cfd5d355a91c9a30e99273930392c48e4a0e4911c903531b]) (by decide+kernel)
def s11d7_9:=s11s 40 [0x1b2fdfd8c3fbf700297ee007d682211ca3000bf71fe805080d140cf40a95f9647be091122a46888104f504ed0a24a4388d97efedfb80468521cd068e0e0a5470719da094bf]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_9:s11L7 s11d7_9:=s11g7 (s11h 1434 3677 [0x2a3a65af487cb926e65c88cf242b42d42fa63195478f0aea4902a2d26dc5452c04a5836a032b82c281f900d100720af5d8a425e8596dd0a74c8ad0d4ee690ca7952fa7bce595996d4520d48a52e54c251422f8989332d9a9372d4564f4ad6a31eb649a2da57a4b5d88e9969972d72b9450bf73142d49d0c7af8525a65b49c32b,0x253825341b58196433d4fc5e5ad6b5ad7eb5902bc648256d36656b2494aa542d46922b34af0ae02b96aad6b0fd40fcc068c039810f42e14d953955ac2f8a165ad6b18ad6b659d6bc52de3923d49056a60f2128258cbf915d19c13d648d515834e2e3ca59094c06d50658058603f401a400e5043c0bd5e8e9b85f1d109e499319,0x56894e914ca0d30b5d1a5142f8c9055fe5b5a4e96894ca3c5a8696857025b584c855159b148a6d2ac9972b64742b64dc442a76930a50a972a6ba8835447b8cb96a8b0e034a087e216ab8d23fd288d56d6cc932eb2c4a2a65dd25270fd851e2d41d4742856b4bd7e2b598ca58298eb36784ad643292aab3b62afc2e30ba22ad6b,0xfa9e2a237011e52d036c0220892aaca55c9a19d725baa6ad322715932e26d52736d494f1478f242a3a618be9993b24cb92b51d3277a43e0cf435f5914c990bec93b26ae42fa8f1e4a156b5cccacf172a77adf981292bb104a9993f15ea5ca9a2a77abbeba3287ee01ce0880246bae2845f14d9d22d92ea464560d6031eb6f35a,0x15717a89ad710ea4e2a6ad3217d3327574c85f1d27ace36d8a3c793e515ae264678e95419674902a92ba49cd353a54f354194950065a044213a5d71422f8b65e2f4fa48b456371031e26e584c69f3288e5e48eb51b645c99296ca8a856ad27488f54ca3c7985f11ad6132b545a6d8e6969aea7a2bd97d3c24742b4dc5f29a8a6,0xa294d664ca3e9591751de9bf247a920a8b052e95190a67aa752f9f4bcef45d5a165dcd530dba218362211104a52ac8baf422ff7cc8ca29532b42fb397d31e6849f0a8aaa48b7648e524156b4512954a3a3254d253794f454c3a009048fe544552058416595db57a55296c25441b701b6858b1007f0036001d0088624d1542557,0x52794bc5585440ccea653a852f0b162c1ea5f0b08cddc276ebf7249ac3cbbe2ad653a852f0385037302c580d90b0a80118bc18b801a0019c01740708ea42fb999b3d6532e49d724f42fad753550d34532649d328f1e0cf42fb899929a2b9cb0e93a574963a4f42fa8f1e5217a6c4728e93b24f1b785ca4a84c73d334be967ef9,0x2540223603178317053b9d07040fe4017406f441295d2f5c58466ee13b7598ca6f28ad5bd60ae00de81df01de848a048986e7ad6f1421e33328f60a2b5ad6b583800837e14c1e406f3046f10260fa0b2b54c55552137521508214f8d65b4f4a76070b12d0a142764b489b8bd8b0b0f6296b5a15ad6b5d4c6a6b5ac662335ac86,0x16d75fa17ea52e1015501518254c1ba41b9c19781154114c0fec06d406cc03b048590a5f0a7145fc4057046610a8c767f88600133a7622980ae0150814f8b5ad6b59cc4662b3394e657bd4df02ace6b602fa2a5c1933a985422390a7caf362514f014be14ee12a40e1a0dd00e180cba0b1807f4036801d6241e3e028ceea2548,0x57062c1aad7d3267cc83c8178a63abb94c012a80dd40cbe0b0dbd087ad6b5bf4b06ac04a25403d5ad6b5ad6b5328a4ae559144de2b58cbc088ce0aa801d80933c08aa2d6b5ad6b5ad6b5aea63535ad633119ad6802a30a9ba89bc56beeb4908a42a8cba0aca780a5f00eb162c60b5ad6b5ad6564a4f59475606546f87168a5a3,0x60b6b7cbf072c84b0e2af9a5f14b5ad7212b1990d5675ad5cac95b306ab7072f39eb254283e81e2a79adb94c20dd60b1a07fa036e01da241eb5c82b212c14a0e083d5ad6b5acd4c5aa726875a7570b5d614bc00b8532c932a512978a71a9e0a1fe00db0b1ad6d6f77c18b172c46a22548b6b3bc50a7ad6b58c56b5c02a338514,0x850ab8ad74eb39d4d69261f5492e7ab5307ad6baf23042af2c91ca572841e1dea862a29e41c5413ac1e8e850ad6b5bc98f55ecacf962ef2a5e085c3042a974a61a9baa81aa22a53104aa8376837]) (by decide+kernel)
def s11d7_10:=s11s 40 [0x37f7de9852382855d0001c030a4297234f885144a0345033d0784fe028238f7c01e47005847007a46820c02353902a57e591ef824448a91a220413d413b4289290e007f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_10:s11L7 s11d7_10:=s11g7 (s11h 1799 440 [0xbc4204415c14184200eae87a0fe20fc20d020b03312a83e8920f8241ec40e44837883d083c883c090773907613a0ea20e820e620e420e220e0207220de20dc20da20d820d620d420541c402daa834882f8834883408308830081e0720881e0815075807488757883380e21d34802f083fc83f243ea408643d2c29e81c5816381,0x84e8c84e16fe426c0f4204417842684264426041ec48378c81b9c84b884b084a883d884a08498849081b8843883480e308489d6641509012423c5c9d08e108d12e8a84608458834082b881e8721081e875887490d3fcc3f283ea808cc3d30e29ec1c5c163c1422864224b7a42200f421c41a0421842144210420c4018420839,0xb415bd242cc42c842c442c0483d0af3abb92ba765dd6f49b6a15c215a297d0ac10ab0756f63fd43f303eb0096c63d38453e838c81e8551d42a442a04853890a615d0a512148214624e85108508850084f884f08158710884608458834882f081f0721881f081587498759069085e187fa07e587d5812507b407a69ae53e038c,0xfe74ff80fd00faf02a70f520a6406f5121902431c6d0c61218a21886ba186274308430442f442e0430042fc404038885c1e85f085e885e085d885d085c885c084f083508080d9d28206e216e20f01ca01fee1f9e1f5c054c1ed21ea22298c1bd0283042d8ea5dc95d3b377324d8fb8ff60fcd0fad026038f4f18a7e071a10b51,0x6f6120f439443404390438c4388438442e0438040e4426439bc28a4437ceb5bd0de3a86e81e86e0868085c8cc92a1b62486d0907b1006120de21b221b020b22435ce43584e86a886a08698bdaa1a421a2217c21a221a02180217e20221c46219e219c219a200c20de21982196219420981c88209820221d901d8e1d2a21920d,0x74b87fd07e907d8815487b507aa1ae533037b887d8c87d16fe43e40f438442f443e0420843dc41ec48378c8011c8728868887b087a887a083d8879887908788801038088781d662d50ef1243b843b448761c87589d0ea10e917e543a0439c4398434042e040483890427c41ac40483b246ce960ff90fd10fb002a80f5318a65,0x81f661f281f1205561ee21ed61eac23cec29a4299c25581be81be01980442844240f16400ff8072832d475cc95d3b3202a24420441c4ef44181d3240546ce991220a256f63fec3f4c3ec80aa863d544534037c81e8821d48818910215d1011220021fe24e87f087e887e087388730868885e8809871288268722882688098765,0x66074e074d869185e487fe87ea87da07ca882ac0f723b3d5c29ac29a81bf01bec1644072cea236223422325bd11811171116191151114111310fc10e810d210c110160e2610141112111112220221e221c221a5bd0a0108d10731062104e0e46103f104e103f101610140ecb0e9a0e98110c110b11a4419a61790170e1ff81fa,0x1fb01fae1f2c1f141ee61eb41eb21e781a2c225274a7f07243b92ba7b787a03227a0323674e87ff07eb07da81569c7ac0c536037e888c889408938ade5e9126112511241123120f4488ea2422240223e223c223a27447043f443a843a44350434c4308406077a02e2142211c20e820c6209e4be82008278820080c080b876687,0xd3f683f643e5c3dd03d6c2a001c9444504358490d910761241e84104406844d83a784913518a6d095707050661059203ff01cc0ca544d044cc44c844c444c04e89608950897889708968983d07b112c1225622542238222621fc21aa205820342004217220b221c2214420ea20a02082206e20b020f0210220a020581d9c1d66,0x12a10e11006108210b910811039109910580bce11493a992bd11e114810c411471042101b106f0e9f1146176d6f4514645100f450c44f844ac48a108a08efa4500e44fc41ec44fc489f089788970896888e888a8839089e8838087588618816880d8867889e086688288821082888168767875a089d889d089c85e6889c089b9,0x560b7b22ae07a26c2258241bc44fc4250424c455843cc43c845544550454c3460454845444540ea240220021482086203822561d402487c09909a1229e229c304a8a688a608a588a5089f0895088f888b087f886b8817080e0851883b88290821882908170768075a87ee07ed87cc07ba87ae1c54083930983d06f113e391361,0x6f63f843f7c3e6c3de063d7c41e8b19d2a0c1ca0446043b44110407441ec3a84453704ac0383033102c9820000e6864aabd2458845846ed22c022be322bc22ba22b822b622b4229822962294227e2744b04484445c43b0431440bc4074414c4110414c40bc3b443ad83f783f743e643e2c3dd83d783d743cf42a081c9c456464,0x40443b84368431840c4407c407849169111910a5108f107c106410541046104515bd168120a8208a2062203c1da41d701d441a4819a817a417101fc41fc01f381f341f181ef21eee1ec21ec023cf8459c45980f2a1029bc25641ca41c1c198c1650100407383215266456c5744c4459445901d3240c04f1d3264c90301b3adc5,0x440c43bc436c432040c877a040214e212020fa20cc20aa4be823882a8823881908100769875c8752069285e987f207f187cf07ce88f7b0f7a3b3d882a1829c41cac1c2416580740ea57a2d822325bd102190c717690a6120ca2bd046101f116c0ea30a850a70072a0708059501cf115c115a114d1914011321130116b116a124,0x8eb996ba745f845f445f045ec4c8bd08bc88bc08bb8903413d3215020fc22ec22ea22e822e6320683675d96f0f45c8e9ffe1fce1f6c056c1ec815100e5a3322bc2ba2685bc3d03313d0331b3ae83f983f943e7c3df063d8c4543839608b608b888b8092162216022482246245bcea2dc22da07a2ba229e229c228422822744cc,0x8119711961195119411931192119111901022100110210df30e051093209302462c776a31e231c315183baba6463446305aeba918b3918a13bc68c488c408c388c30a7aaa0a49209dcbfb52ee5ae9d9903513d9215220fe206a3675e1d6f40003fa03edc0adce3d94454483970992461449d1841183118211811180120f45fce,0x8d888d808d788d708d688d6070a8811080086f9891ab0dd5d1aa1235223506ba34e274698522426402cf2eca34a07e8d20bb8f29aa93c81b9a5017ae489256c1cc41cc0122812248f263abb893217f1260468c46884684468040843814493cd27119f0bdf119e063001e501e40747a495a072f1919d119c119b119a0dd199119,0xeb08ea88ea0811870308732123a623a40c60077e269e94ae8e886e8e808e788e71ae8e688e61d408c8f3818470c4d8d2ee70a88e588e50546833308e488e408e388e308e288e202548254091c338499049811c213bc68e088e008df88df0237023683a1070a8d7746f446f046ec46e846e446e046dc46d846d446d046cc48d90,0x910e510e10e181de70b96f417c4160421c420438f097ce3b0e3c0e3b0e180e170e070df50df40b6b0bd902a20f4202a00f3215d906f4ecf66062f062e0735073415c50754ea3cac39683964663960395c471e8c70b0d381c37d437d017d98e4a136b9cba2752f9c7a36ef3858ed796d417b0261ccc4d074441fb47de937245c8,0x85ed05c5891e911e80df479c5c8f2870e08f308f288f2091dd11dc1a802081206fb070408e208c908f1891e2100213151c12b80e6c0cce080603ac355ebb3878436439f4491e1191e011df11de0749d1dd11dc100211cc119011db13bc670e870e08ed08ec88ec09dd1d7126a57a2d83241ec44acd741bc4e89b088c890be10b,0x689010900890008128801870486d186c788ff88ff08fe88fe054784ae839b8334020200eb891fb191fa123f21be8fc03470f08f3070e88f208028812880186fb870489239a238a2464c46444d493d1f7391f611f511f411f30e24101b0e2211f211f111f011ef0e210e2011ee11ed1a8f608f58812070408f505ef8ee694866b,0x1210114812483c48384c736890689060905870c880206fb090509048904090389030902890208f8890188f788f708f]) (by decide+kernel)
def s11d7_11:=s11s 40 [0x1a0fb188d0b6a11b90cac8d6021889a80d140cf40a95f9647be091122a46888104f504ed0a24a4388d97efedfb8c14bf69efd25f84397c52b7afdef6fefbcc0a470511dafd32f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_11:s11L7 s11d7_11:=s11g7 (s11h 1592 472 [0x1a4e244e3ba44c244a24482488c48884870486c48f308f288f21cd479438644020409837e03828473c4718465846304884491008030d4af5d9c3621f01cc0243e243c25748744870486c4900616ba32824342778ce1a0e1912191218121713ba42c2e6a4854490a0909890708df4834484848443868401437dc2a401ce0165c1,0x90048fc409c401c382c3690364048f848f448f048ec2a4425781ce419a41014148e848e448e01d246e2748d81a46a1c3623cc1c3423c82012204e200e1bf21c1623a0239c238e232e232a231a352341246621a7a46424622460245e245c245a203a1c4824581c44245624541c421c40324522450204c1c141a5419b017b61718,0x2e893525c0dd25b125a12591258124f1257125612551254124c12530e1d10090df90da50d911252125118a930960073b066b0599040704e654940493c493849162124d124c0e4e12492c3870402037e033642f704924a18a92095f073a066a0598040604e6549244920491c491849144910490c48bc490848b448ac48a849044,0x626ae7a64d8e93db9de92472244a2e46e83d21a3381c4c724d824d624d424d224d024ce24cc24ca24c8205020141c18234ac2f8c2a501cf048dc595eef387c1a46e248d8488c487448fc88f408fc08f389dade814080502f9c18248e40d466846643764f6d3277a46a244425741e991980e1f06931893109308930092f892f09,0x201a3625508d616e747893e093d893d0c93c8bb493c0927715e93b070f880606fd054b039f02cd029324ea24e824e624e433bd1c4c249c449c049bc49b849b440a4402c38344696066d05f205c68869e54a84b0839e8336020402923a1226123812241247ec647e847a447784ef403040a4402c37e83834491d111c91233a233,0x4802450240223d61c7a1c0223a80956235a234034eae129212911290128f128e128d1928c128b128a12891288128712861674a144a104a0c4a08403c4038403438046d152e12c40e7e0cda0b36081403c01d2a869e9408940093f893f0d385c4038079849f47749d8493692fa4c824a62496247e244024222416240023c41c76,0xae124aac4aa84aa44aa048d2e0cdc0be60b8f0963074012a712a60e160e0112a512a4126f124cc67e490448a44878480847b0477c38f0403c403847544728468446383b184a8c4a884a844a804a7c4a784a743698364834b4336c2f942e38102414a704a6c4a684a644a604a5c3860403c40344a584a544a504a4c49b849941a,0xf05c91c9c24d4c9e95d895d092b912b811f31280101b12b712b612b519b54ad038844ad04abc6a506253a20541c04256603d03b9a5e17ce0b3803c2324e0360a926711ddc256425622498248a848f68c8438815072b8701025608d78958095789410338844ab84ab4476847644ee956092771874c920c19081132639b45c9351,0x7a6a364259c259a2598259625942592258025683250a253c20561c061a6017d0259024b1c77a58c27b52c5101d122c127e0e2012b401ea12c41dd278124e2249a04922b120d123dc320be20561cb01c06095a23621db82586258425822580250820788574db2a49344e920b02d746c04afc4ef19c40257c257a243224302774a,0x96f896f096e896e096c896c096d896d0869e712896c8712096c0964895a894308080da4fc25ae34964066e0a0d12d61dd279124e4249a44922d120e191ef390e1101010e412d512d4384ae11b4074c9b7cf4c9fc9de925613a641e991b310be349936969896909688968092f892f034f4ee9678dc99de924aa274c83d32779,0x1b12c046d8d7434f388c4b9c38884b604a004bc46945425e03ba17825de25dc33bd2ed0697609e97589738712097509748974071289740973896d896d097309728972080d890b89718d4aa04a1c404438444b881d38772a601d18649cc6e15926a116212e1122c133203626a49c248b848f80c8728808872c8708825788da897,0xc895489448809870904b28337897f092fd1de97e09e711096c8711897408ec097d880e897d097c897c1c3a8097b8ee93d09275124d8249180907891f21217c20261cb41c240962236e264074648a4097b08f99cd4bd44bd04bcc4bc84b9c4b604b284ad84a204048454c83a38aec93a0d8aa49ac6493c49178c8f889d0b91012,0x1a2618278b3a081603dc1d2a92c892809228918890f890a090308fa08f188f0088c880b080a088d89858985098487958709870208eb025988e588dc88d108c785e930012dd13081307074c928b10151b493061315360e922774c144ef4f496049221c90289d0152de9821c25908dc0981898109808980097f897989790974096,0x1c251a2030202e1c28234c82fc42a741d2c48dc1ef124b42491848c84884490a8908090388fa89dade80c080b82f9c282425a0346e8468c37389844404c4877a60225fe25e825d225bc25b826222620277a596258225702560255425182514202c20281c261c08261e261c1a6219ba17e017201538153412cc0e940e900ce026,0x726462774c88666ae4c844f2f4990098f8b92cd12ba131e13531d131c1929f10341b64ee98d9cef4923315d1f613a63426a63226302787a0687096c2378324c0c4b804a3c40646ca9e074c0e261317131617249746a62a26282774c4c4f77a496c49239c90409c3d0191b12d446ec64f77a60425ea25d425be25982572255625,0x8240719091a68266417f02662087c24cc04367836703b58a3f103007d04552855203b5820680f80c9979ee997099689960995899507138719081b0824082fc02fb126505bf252621680e49949cba93281264e264c07a42185c1858b79ffc5e99259c25762540206a36927bbd92468723ee270f40d46c4b711bd35d0d32513241,0x809a789a709a680fd84d284d2071d09726982696269426922690268e268c268a26882686268424d044d004cfc4cf84cf438e849f440d8389c499e1cae99d8933a133935d33813a66e07e99b0853818551324ec4bd02a4080708354cd4f734d42fd426f426f014e019c412f4103807c807c4b70bf09fe17d899a09998952094a0,0xb8d8b44081e03ec1caaaf5d9cfc20f4249b10c94b83b8093a6c226c0206e26aa265426be297ce3f135e135d135c15ba6b625c935a12a5129610490e330aa6181f3135914be9ac09ab895456c6cf06ce23f07d4f74d58d74d548f38ccea09226a426c2fd2dce3a1295076c05a10e654d504d4c3d293522dc2fc02fb135114be9a,0x17695e9b8091cdc26de228e264db838f849fc40e038a0697d36d126d824dace4da84da4391439106d3680e4210420e401367136612a61298104a0e3413650bf82dcce00b930aa70771134eab93640e3f1364126c226c071c501c682070209426a6265626c6249f840dc4c4b403a]) (by decide+kernel)
def s11d7_12:=s11s 40 [0x68827a8276bf7f6fbce36477ed8a2bdc6c1428d626c8dfdfdca26c97a8d07cb64068a067a054afcb23df0488915234440827a82768512521c46c88a243113d1a0a7188e0c2697f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_12:s11L7 s11d7_12:=s11g7 (s11h 1167 4977 [0xdd0652fa272c83d75d915ad6adc5772ce4f12138fc3fd746538a44a1f533882a7c25a41d6019c848585a3041001f700fb12d6739143910659a8a70ae60a71a99ba9c8409c8019c2172815500ee61a680db8a11994d139ee38a438d427271f19eae58a8651cca99d228f65cf578e622dc53754772169676aba449c7c0ad5b8aee,0x9d733390815af5a55123cb099c862d26b34514fa5d6d4e38042002dcd360bfc0aaa077c05a401f81346aa26a5336a6ab8a4a33297cb1cae1c7061cbaca8436579594d26b43d75656ace72182d728b67210255483bd8208807e0276036e5e9b9b862ea4b83aac2112748e7a3bd4bd0eea2cea5f1d129e5ee83d2eb923a3c15321,0x3bf8adc572664ec3ab7a5df256b5dcf267a534a64a8caef2a71c869b85fe855603bf0209007e82865f139004735a476f515f1c8217908081b72f4ca60ca9128e580e393505dc5424c37ca6dad594d0a31a7b96b2526e5265db558aab077d05a501f90bd3276ea4bb6a846a6b9e1432f89c827cd87516ce400bc8a0e0dbe90ab5,0x6765dca9ca3ae0aa4f258eaae2454e441786714ab715c91c9e25cd2f8a5a5807a084ce450526de496b178a5148d5445dfd4e2e047652dcaa0075b07478a0b498e590e2e2e35df14309084513914f9ad950557a274c8eb42b714caacb264c7370bae354b88154990d70f002ddc8af714ca5f649d9078ebf4b297d2e1d326ad4be,0x7019c6180a172a154412d40ec00ebc2d0b4c0826040c01fc639d123afb241a9e561c60261d00480eacd5e617a754462861622794b355c5e9692b2abb9376570ebe2b714ca5f4cc9f93297c741e97134ab8992964d95565e494e2f0aa1075d033d27396838bcc8579250c282657850cbe2d9c887cc7975c12fca8ece0db9e0a2d,0x9bcd195aa4aa5f56e23c4899332764963a0f4b8a3557d587630749d907ae2914e46173d6742ff6ccb49e93f2ce604cd9b32a1aac0ab0af3ebd729c62234e4301845518c3b103b082d381039eeb7cf795fa48454e85f38c46b7f3ebd72a0c30452a974bee8e4625f5ddd3412b52fb297f3326c4a84ab02ac4bcf2f5aa7180b59a,0xdc1347211dfab52bd00521cdc63ea99266ed874c8885f01462b4298565e9699264b4d08ac40c78c8508e9bb8595e25e8ab105641502b1d3cd0a6e72aaaf56a76a0bb0638028030e02f455904108984df04de018e00ff0565580241402c2c1158c2b4c9a930e9dcd5956154be878a39264ec83d6b958ab3ad5b8a64cb92e2f4b4,0xdae29d1cda0cbed6ff794742558896b850a1332724ab60825114b89669c80762ab595633255802cc3c2caf4b4b36d5556b5e9eab2123d2f928ac36ff294e60049259216495f254ed60ed50da70d950ce40c0a18564150b2ad42ad025b42090208c19d416a010540820040015a13900e615a727813139a120a0455984111133d2,0x8ab9083010b543420d020c109da343993290a11d160aca2fc4a76b829e676596a64e430e213e1539606303018cc20bc4fc20b395ebb39f8b79520d10614572fc2ab26a25157012de105c0cec082e04143624ac95db24b423a2997a99a695a63158d5f814e4907467286058c55b84b704138413085a9041602090101193257664,0x210cf4c2cd428bcef2ac5e99769936aa4bd0d900523067a15a5cb936a25337699214c850ad9262dd7e9564c96b999195727288]) (by decide+kernel)
def s11d7_13:=s11s 40 [0x6826ca27e590127d12205fbfb7de5252fda0b942cf949f381a0bf948d064ca46c06fc7e1a2819eaf2c470127dc39c11a0ff444bf548fbd02fdfd943f9c94af1cd00a95f9647be089b2a7f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_13:s11L7 s11d7_13:=s11g7 (s11h 863 5205 [0xff2b457634644cc56c17fc53b642b00085c21002af45cbb1d326db4b14d0c4742c525198bff2f229472d65b4a00a462af020cc43085848dfd59161d2d1e944a4ca56b97fc53b605a352724fca799e5594c1939484852cabb0aba0832083105ab0215109dc34e9b125e8433d3268b0ebb4cb9748e853067a62b29b5d293268a16,0xe8117c7441c08abd3962d701100213c9e76a2b3b99894e24e6541b46388041e4395c498c512f4c802f10a39a4274ab2de49c4ae3aa0d61dbe1c362d0a15f66a290ac746cab7ca835076f02b39444560841b88a0e1962d902d68114810f8985b90867a1fc95833d3200bc4d5252597a3415b5541a43b746401795a56c33e519cb,0x4ce4a00bca932a4f6577950730ee110a5b3aa564d4a594ca26749e8a7b2d40a839083807700561041c82d78110895e2cb84036123128e4e1b27e54ccdaf0be7701c397a8bbe9c521005ae264e504c093b550711005e09cc43cf664a51cae31e8a7100852d66930e992bb259b72659d1d9d787289aba0a8370836093b3bdd0541,0x737013122d5dc912a8e40108111c9e786ac8632084313422b0740c78cb3d15de542003b942b1821245cbb210813f41d32e3dd5df541fc3b9040178b485005e2613d15dc541f83b8c5f2014813a9a3ebbc2ac992945e51b94be54994e7aabbaa83a07710ca520cb04af9a741828158610740b660b60045404440e802f06653d9f,0x14f5d73768532578b2164e99674ba13ae51abeeafc2a1061cd0297d8e4e06de8419c9159224423842305631cb16d408bc140148b639086a0b032e44909ed5484936bdd8f2bc52ed15714d0a1ec9455bf1e25965f401786de841073e827f2d18b46aa1041dce1dcc2c84904ac80ac70845084405b4022e100520ad1c8420b0356,0x104ac850b3246a84588acb084d13423112d6930a89ab9e4d7bc94999532738098508174900a2b2cf48d2c0ca84607748c802916926974ce48e88156142855ebb3255aa2ab002a1141dd0159410980b6c04602d228a8448d401495e7a67a4a9500a4148a2a110352bfa67a53200bcdd14e621fca62a54e410e2010870e5715d2d,0x19e814281068090409004cb232606060e88ad004857053f1060460e8569033c820c811f8b5a4c92cd6e96e49d508e11598109c216dc1847c046e200bcdd26651cd68aaa5a49ce23721424732a5fa4cb00a464014893499612542343ba8312a652bc78c8e990052264d15d348ccfb4a3ac92c59e9934574d35395c9e54f9498bd,0x2142b9e933587d50910eeb0bd3315a20ac859057d8a14064e189017a2b502b4c2140]) (by decide+kernel)
def s11d7_14:=s11s 40 [0x10042a35b090260a341c2810891009ea2a5837d051a0b341b7822440276888e0dec0de81bb067a3f0d140cf57854afcb23df04bf7dea91a2fd02bc4f504eca2fda0ad40d3289f6be14469d215a947f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_14:s11L7 s11d7_14:=s11g7 (s11h 1092 836 [0xc4ecc4ec848b04250424c3bbc36a0365c33983058653d853d453d0216453cc53c82b602b5c25c8214c214819ec16e0106c401640553c453c0510453b853bc53b8532c49d7871088e5813b110921183c29da10ae22b58214453b053ac39f853a853a851a05398535860cf456a8902546060a748a7409fa02acbb539c53981d0a6,0x5b9041c0ff58fd4ad112a1e2a1c2a1a2e5430542453304ed04254542c5428510454244710890980e581183e15b210a815a02a102541c541853a851a4458853a8539c535c1d950539504195e95031502129fa29f8325c21c3c24ae2a022a0029fe29fc29fa29f825c229f629f429f2298a28d07228e29f03bd22c194f705f3bb,0xaa302a16299c276c258e21381de2230902b70217816ec3f55950714ec176929b232a2e2a2c299a276a258c21361de01846315b610ba0b741fcbcfabd50614eb162aabb536064a8a8a8a03a54442f4a630a349c9af0962884b884b0b9bb544ce657b2a243326e54444ecef4b14e484d0a8802f8e8ce70c1738ada097308560855,0xab94fc074a92084c09452192a4628820e7a4ebc548849963aa945512a2225c232a42288227702592213c1de62a4015bc12e810c00cf82a3e0b7a083a1e2b1f2a9f61c3c28fa32f7967a5478547454704b9726d4fa1337699873d32f7a4a8d8a8d0972e4da9f232c555326654645797a4edc4b2042743bc84c56e842f82de07e2,0x16fc3bd5946114401514150c111814ff14ef1363195ea858953512a682a662a642a6220d1c65390537449874cbde39e9530152f1875da65ca7f03a54b84c952d12a58249dc8965084f877a0570056f8431043082df0782a54605458542443b453f453b84994dc075ef4ca958a950a94873805158a940a938a930a92859eb962c,0xc565da61d7bd92a7e254f84ef04b3442a03bdc5ef4a9e8572043602e0876ab2ed260cf5cbb5ca80894421254f04953b153a074a9c8ca968a6809dd89660850877b061608ae3086505c00ee5e7d5151500162aa929ca28842ed538192a5825484649bde94cf1288024ee84b2c42803bd454dc54d834ec30ac2b882b842190218c,0x707e6546ce51404b444b4042ac3a141f915d236438843802e20752b4beaf49546193a5752fb5bd0ab3922b9ce55145510b7abd2550c574fdcaf55085cb951a3944f25f1d24be24bc5bcefa12550444398aa008ae83886f086e05c30eb54c95e573843983a4ef84b3c42a83be4ec5280749de89670854877c1c8ae5086d05c20e,0x759caa90aa88ef57a61aba7e77abd55013692a382ba77a4c2fa7842642c442c04954f1910f2326c87610ce65649e08857832bac21e45da62bb039d433d2a8e2a8424cbb4c9aaa703a55344c3a65d8e993554c12655205c3a552c49873d3278025a6215c1df8257967a64caa50aa48aa40b962aaa2889df89690856877d8b9954,0x35b156315621561195601889619328de2abe0b9006c62abc2aba2ab82e49833d2aaa2aa82aa024cbb4c86aad83a55684c3a65d8e7ae64355644b874aac09317a649e2085a832cf4c95e92aae2aac2aaa0eb1b55ca8f093c310b4069772aa87362fabd51d15d270e36342cc42c817f92554c574edcef1a578be9887710ce5545,0x82e5821001af01ae11daa8fa28e22aec255d43888438447270ab98aba0a388b957312ae406c6255c05570617300d742cf4cab88ab809325c44b086c21956f156e3b956d195eab6019e956b12ad40e9976360831f863283a547c4a38092ad22ad00b922ace06c82acc2aca2ac8278a25ac216c1dfa0e98a020a0106c1067d05ca,0x2b122b102b0e28e424ab98ab88aae82e701b00ac30ac28a3e8a390dc71108708907a1573185c8158412560c49582129a2320f22b022b002afe2afc2ae82afa73bd2d71957c2de83c07310a438aac8aa60a68883c89ae89ae096b883c077f877f06d486cc8674062a0cabd8abd0abc81b20abc0abb857684bb043e033f02e6]) (by decide+kernel)
def s11d7_15:=s11s 40 [0x6825d127e590127dfbbef44a91a0401a123548d066aa41831fb42234682250b2024fbf7447f68a95ee34e48e340ed41c100a95f9647be097efddf7b4408efd02257bbf7ee8152042bf]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_15:s11L7 s11d7_15:=s11g7 (s11h 887 5514 [0x8c23355faa17a244bc043f0d8ba0084406d0021414d762c01701355951c48217272639b442681d32ed8bd0b357ca85c1df3452c2b5ae2625eb74a48daa44a9c7572150b70e4811b541b3419d218aa715dc12ee10fa0cfe0b9e084206c206be32bf846bb165763878ce15936ba32a902a7473706babbdade85b8cb92117244b4d,0x41911ca935566b456d3543043c045c94a72524ae96f27290915de7110411022283c68733245d2036b0bd0a4c3a61d337619e9959ebcb46a564b08e996850a4b5a65a18821b1150bf0b4a994b8880133e917440da8425e85214293a4b5faa1801e005ccecb094d8e450e2510be0e5a0634087f1bf86d272bd7691cfa22c22447b,0x82142b347e5130a9ee5e8d50cc10ca130eb86aec8985d76697dee54e90d9197517d15e21110241b6885d41ab5acac84ed15432c451c147220c86c072c82f3ada0a8648781044382eb8b9761b902ea039e93ab494fcb19413640170967b9a00b84dd55a6a8610c82594b26c8830751e50ba606d873f16312ae6b4564b4f30e802,0x1140bb206e625a42fd94a69142fd66425fd5b8950d20f0813217e990b392f5b32b2feadc4a86887838c85fb495b0b0989ab8150d01b5db19428626d3492a65285957259756df5b8550cf10cd0f060af70af20890088905d8036e147f49725e50b28be7831c28b10662cbf2e286e42d6b59c989daea8670730113472c8d6da9c8,0x2229d573c939b409aca657e96de5437c3c345cbb17740de4287c0dd449d2ceccb4bf6b70aa1bc1e18257a17ebb4734c255e55aaf4afe2dc4a86e8785857c057a8449844782ed01ba08e685fa69e99797f56e3543703c2869805c24d349e53cc84f5aa88f0894989493bfcaffadc8a86a0869878486e5223185d95e815e611161,0x22a82960b54380399c4c3ae1abb22d54bc5386cf3975f91c9e34eaef6b7a1c0722be822541d06ee0bba356b2c953336a592b2e389042e468f3934268c9a165c59eec5dfabc524260e605538bbee55b7a1321cfc18ca9dfa130300b31acc8b72aa1321e1e1e1c15f815f2113a11282c379045de037616802e058f529d51c48217,0xa9493b27388914582194cfd2e00b8e619a00b831155f8a8741cfa7a6564751a5969afc543984b889905df037d12d2143b458e8535ccb4c3915867a8396f25439c3c4064017092c745399a8d2cc95e85fa69b28a38730072207118872872c8c666ca659951c4421c22393841e864b88960743610c03001be0852d4b945aa978ab,0x2142b9ea225c1950f00f110bd33765168472863a02f282b0e201597a28b425ec2288228417a0179c0dfc04384c3b3431a04bc885e4043860497a08a005e6010d1692d2609a5128c354b8ab7430b7daa1d421d22457d9c44d844d02f001bf085fa8964fdb32533c]) (by decide+kernel)
def s11d7_16:=s11s 39 [0x32906c60ccc14383db024a067c0a3810b07ba15341bf8265035e0b24fdc19b41534dc99906250484127c66c0a98dc33012100a95f9647be0912fda0b1410d449f6ba22469c2197a27f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_16:s11L7 s11d7_16:=s11g7 (s11h 1052 2295 [0xa480cb0702f9e2a2ab62a9c29a4272c26f625f425f221e621e41e2a1b561b3819d418b2315fa12f85399d5560d160c160b0388160a160930b5c31442503820381010f160815ea11c8a25ec239684be043c44b0381c30b0d50e00581858145660572439f458105810580057c461d549c396c35a32b018b010cbb49601160010a6,0x11d810f610f5130cbd937290027697d3dc3921f0294c0be8dac0d9d0ceb0c5a38afe097d294ce8b84a884c070a0708624a961b161a161913561815ec12fb10f411c8a243dc396858528706626ab0b89616161515ca160411611604160115f21961416131612161115eb15e415c915981258404960f129a43272c74be9bd88a40,0x11e3127b2caff0afb879e93000f1a162116201874c93217e961c161119772ed5e19e993df12fe10fb0f180b01274e0ca1c70af70acd093de12fd10fa0f170b0027ce0ea1c68cbb4961616061257d06566857b44f744bf043e43c5862bfca13842871833eaf42fd6151605176af98cb0f8b0f0b0e8b0e0af28ae505e9480193dc,0x867aef0150e584f884c1444103c7829201d26061e3a2b3424b14892c502c4e3264961f161413376995f013e1130210fd0f1c116084b9c11439019f42fd61e1613176aff8acd0ae60caf789599033d27c0260225fe21f81e361e322c4c2c4a160616044c99b382a871e256c85664495ce162416231622161d1618111816121608,0x8dc58d851644f944c1c441c3c844c9621195ac399530393e413e311050e843b98b0621cabf95a1ca01c98cafe4b1a8963416331632163115f93bdade8829c9602ad58c058bc4bb9258b8e4eb169dcb101cad58ef4c1864a978ca2c093861385130611e401e3e2bedeb160b1581cb0b15058585828f2624dfeb80287240722257,0x119110b002416411640163f15bd2a6c251744fa84fa44c38442c3c983c9458fc4b1f0b1e81cf0b1e058785848ee614a57ac705f0b7ca873407322ed3e8130d110a0f24163b0b0e0b08100483696f2b1d0b1c893696f2bbbe9439e13e7130c11090f2316380b0d0b07073d327cc261022101e44257967a61d2bd32e495ad10bf5,0x70566840120ad8095e85faca42ca228be27da262022221e522ca02c4c32b5e2ca02e4a9b8945e13ec13eb130f110c0f280f27163f1162016143a9832963b3af65bdd439c039b164f164e164d164c164b164a3945c1649002416480e26130f1119110c1deb1f8afbe956471646164515351644164316421625395ae0e26130e19,0x42fa59d5c8e83a72f356acae2cac4beaf589c49874c99325764eb2a92f867a17c74a9d094631315131411241123122c444aa564aca82ca620ea4cf78a874c324c4c4488cebb4d79a87522d9bc9559a195b21769442128c21c8c1c4c22321e562bec15b095b4b7901880e9456c45ca3009f70988888907950b200acd0bb54d451,0x3209802f15e9663166213f01661117c1660165f165e0f3d327e4263a263822e822e61e5e2cba2cb807622cb6162812045d8b76a875a0758257a458984848bbbb943b1153d13f1131b11720f2c0b3d324c5c44a0ce930e802e172c522cb42cb22a7824c58449cce2fabd628074ca9d8c924ba351261125130e99925960574ea5f,0x3005c2bd26e49675167413f0167316720f2e122c4ce59c459c01d85fabd261d2cde26342cdc22f82cda2cd8326e4fd04c7c45e045dc4966b112122cd422c58e24142410ba943b417325ccafe4953e1292e2ba74fcc4c7845d845d4ee62c54240c575ab43af03ae395e014894971b96691668131a166716660f2e12bb95ab328b,0xcb890f074b3f8d72a87762ec74af4cb3f0967d132411821967c397121c5cca1dd095ea4c893f811811976b3d8b3d0c8b19090d1343b7074b3c8c5e967816770749fb899188c007988af458c0486096761ae750ed82f49fb099108bf8798039e997325ccafe4953f129302ba74fd44c8045e845e41f9162e364838483174a876a,0x99763a65268499288c19cb408b40095e]) (by decide+kernel)
def s11_d_7:=((((s11d7_0++s11d7_1)++(s11d7_2++s11d7_3))++((s11d7_4++s11d7_5)++(s11d7_6++s11d7_7)))++(((s11d7_8++s11d7_9)++(s11d7_10++s11d7_11))++((s11d7_12++s11d7_13)++(s11d7_14++(s11d7_15++s11d7_16)))))
theorem s11_l_7:s11L7 s11_d_7:=(LA (LA (LA (LA s11l7_0 s11l7_1) (LA s11l7_2 s11l7_3)) (LA (LA s11l7_4 s11l7_5) (LA s11l7_6 s11l7_7))) (LA (LA (LA s11l7_8 s11l7_9) (LA s11l7_10 s11l7_11)) (LA (LA s11l7_12 s11l7_13) (LA s11l7_14 (LA s11l7_15 s11l7_16)))))
def s11_x_7:=toC256 s11_d_7
def s11_d_8:=s11s 34 [0xd1019e02a4fcb077c10441506810013d02760a0940e06c060140001c05f40bd8d0037c44020e03008f0206a04004c8242a3f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11_l_8:LevelN true s11_T 8 s11_d_8:=levelStep_fast (nx:=s11_x_7) (s11h 1233 84 [0x8aff48ece04c194b4285856b5a3e1456bec58584f05142af15ad6b5ad6b5ad6b5ad71647a48ad6b5ac27d319ae66a67d4f696850a5ad682456bed6b5ad6b5ad6b5ad6b3734268ca4295e2b5ad6b5ad7df4df4bf94b42850ad6b5afb5ad96b5b0ea9142af5ad6b5ad6b5ad6b5ad6b584fdf19ae3fed2d0a165ad6b4e2456b5afb,0x7f69330b0b2bc50ad6b5afb4284b3d0a16e5af66954a6ad253299ea90aa64c95ebb15fa50abd285204a851b2ad534d296850a15ad6b5f7ccac28b215788e850ae14e995ad25972a74aad6b5ac2713153ffb593f24a553dd5909e7ae4eb5ad272a2b5ad7d8ad6b5ad6b5ad6b5ad666684d19f33ea4cb54fd214af15ad6bed654a,0x6b5ad6b4b29a4684d191555457dad8585d85142af5ad6b5ad6b5c4d9cccd6b584d548cd6b3326a4dcb79b7bf99b36a7bcfd915ad5b515f624ca934a5aa9d2a7529eea89aa68ab2ab7f15ad6b5a15afa7f32324a456852bc56b5ad6b5e4c5f2928a57ccc9a53e249353214d553c5512550d552542156bec532161642c2b5b67a5,0x94c5538950c54a555655ad58756a15d95efecd2a15f6cb5ad6b5ad67e504a19af362482520d490544c294ca59a9a0a6b29f4a7daa2eaa52a96aacaaeaacb2b8eaeb2a197d5e2b5ad6aa7c4f99533366748b58a2bed6b5ad6b5ad6b6f2e271ce49df2bbc90aa49295ea5aa9b4a7b2a54a9c2aa8abaab4cadaa8b2d3e0a2ef57ad,0xa0943285f954bed90a15a95145662564ad97d37649552c953856095b156c9603581150f0a4d2a2b0a5789495e695968a851ca494dda8aed93257af267e50a15b59ed2b5ad46aa13f98cc5733a9dcd34c59fb24d28a4ed2aeccc53d551f55a559956695eb57b156b5ad26aa773159b9753ca48f561d3257ad726564aa8aca252a,0x8ae2aaf2a857db3b0affac2ab1faa4cc2c2c8b4b499c9241a976a6c2f4feacaf2b50aebac52a96b5d8abd321614c884b439bd3f64b5534956b53a2b32a8acf2b9ab0faa5d8abd6b5ad6be9fcc84a79512de674ed92954c253814e853d9503547951f54a42aceac92b52ae0abccb09a8ff1e149a655614af2d2d256472ae9cad9,0x9e12452952a70a9fcac12b06ae62b9aafeac74a9874c95e3b31392765649aad0854993515df3542a2c855e29327285084fe63315ccea77354b2acad531d56aa6f4f8925d4cf53b14526b1576b82ae2add2b76af52c4eab5a4d34de62b61d32578ad713f99e95d31a63cec922d4c353817dcad67729f8a822a3ea9b2ac4ac1ab5,0x5e1578d60155abe1258f164f59f1474ca26cbe563a6542588552794bd53d551255aaf15999256515dc577952ec55f072c96ab5e4f67d33727255cb697b37279c930a5ba9dea862a5ca9b2aa2ab42a6415b557695f7582d634592167451e149ab55614afd9a89c9989332b37956662a42e1aa5f6c852d7d33d27e553caee5e4e5,0x9732fb92bb28845e4eb454a990a79aa3ab66ab325d8abd9d576961b59616cc56232e252b72482952a642a00a8eab33cacfabd0af4ac38b2caa59ad25aec55fb3352a65a4d79d53f648c52954c453f15195551572566d5e558616555ec6c65d99a9532d256ac45ab3a257f914a51a984a7d2a2eab54155b55b9582565d59956fd,0x977243f32c7288a5e4e58a9a0a7daa4abd6b2b34caf1ac48b30a8e96b5d8abc75cc]) s11_cfg s11_l_7 rfl (by decide+kernel)
def s11_x_8:=toC256 s11_d_8
def s11_d_9:=s11s 1 [0xff]
theorem s11_l_9:LevelN true s11_T 9 s11_d_9:=levelStep_fast (nx:=s11_x_8) (s11h 19 84 [0xad6b5ad6b5ad6f2456b5ad6b]) s11_cfg s11_l_8 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s11_L:LowN true s11_R s11_T 10:=lowSearch s11_B s11_l_9 (by decide+kernel)

def stop_T:Nat:=0xdccaf8ca500af00a
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,0,1),(1,36,38),(2,1,5),(3,1,9),(4,13,29),(5,6,38)]
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
theorem stop_s_0:SliceProp true stop_R stop_T (0xcccccccccccccccc,10,[5,2,3,0,4],false):=mkSlice (w:=2) stop_B s11_B s11_L (by decide+kernel)
def stop_Z:List SliceD:=[(0xcccccccccccccccc,10,[5,2,3,0,4],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact stop_s_0
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[1,3,12,13,14,15,17,19,28,30,33,35,38,39,43,44,45,46,47,49,51,54,55,58,59,60,62,63],[0,2,4,5,6,7,8,9,10,11,16,18,20,21,22,23,24,25,26,27,29,31,32,34,36,37,40,41,42,48,50,52,53,56,57,61])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[2,8,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x10000000,0x40000000,0x200000000,0x800000000,0x4000000000,0x8000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x2000000000000,0x8000000000000,0x40000000000000,0x80000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x4000000000000000,0x8000000000000000]
def stop_QM:List Nat:=[1,4,16,32,64,0x80,0x100,0x200,0x400,0x800,0x10000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x20000000,0x80000000,0x100000000,0x400000000,0x1000000000,0x2000000000,0x10000000000,0x20000000000,0x40000000000,0x1000000000000,0x4000000000000,0x10000000000000,0x20000000000000,0x100000000000000,0x200000000000000,0x2000000000000000]
def stop_C16:=toC16 stop_t.cuts
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 1 0xfffffffff 0x1000000000 (ofL [0x1000000001,0x1000000001000,0x1000000,0x1000000001,0x1000000001000,0x1000000,0x1000000001,0x1000000001000,0x1000000,0x1000000001,0x1000000001000,0x1000000,0x1000000001,0x1000000001000,0x1000000,0x1000000001,0x1000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffffff]) stop_PM stop_QM stop_C16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def stops:=Packed.states g_in6 g_bank 11
def stoph:=Packed.hints stop_code
def stop_d_10:=stops 1 [0x1ff]
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nx:=[]) (stoph 0 4 [0]) stop_cfg (LevelN_nil true stop_T 9) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L:LowN true stop_R stop_T 11:=lowSearch stop_B stop_l_10 (by decide+kernel)

def T_raw : Nat := 15909802181449674762
def wit : Circuit := ⟨[⟨.and,[0,4]⟩,⟨.not,[6]⟩,⟨.and,[7,3]⟩,⟨.or,[2,3]⟩,⟨.or,[0,2]⟩,⟨.not,[9]⟩,⟨.and,[2,8]⟩,⟨.and,[1,5]⟩,⟨.and,[9,4]⟩,⟨.or,[13,11]⟩,⟨.or,[14,10]⟩,⟨.and,[16,15]⟩,⟨.or,[17,12]⟩],18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 5) (p2 := 13) (p3 := 29) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127196__k13

theorem PEqualNP.Outside.V_meta_127196__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15909802181449674762 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15909802181449674762 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127196__k13.upper, PEqualNP.Outside.V_meta_127196__k13.lower⟩
