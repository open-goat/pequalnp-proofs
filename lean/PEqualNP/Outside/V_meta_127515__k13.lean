import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127515__k13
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
end Packed
open Packed
abbrev LA:=@LevelN_append
def g_bank:=gB [0xaa00aaaaaaaaaacccccccc0000000000ffffff00000000fff0fff0fff0fff0ff000000ff000000ffff000000000000ff00ff0000000000aaaa0000aaaa0000,0x303030303030303000ff00ff0000000000000000ffff0000fcfcfcfcfcfcfcfc00000000aaaa0000fff00000fff00000fff0fff0f0f0f0f0ff00000000000000,0xfcfc0000fcfc000000000000ff00ff00aaaa000000000000cccc0000cccc00000f0f0f0f00000000fffffffff0f0f0f000f000f0f0f0f0f000aa0000aaaa0000,0xf0f00000f0f00000cfcfcfcf000000000000ff00ff00ff0000ff0000ffff000022222222aaaaaaaaaaa00000aaa0000000ccccccccccccccfcf0fcf0fcf0fcf0,0xcccccc00cccccc00000000f0f0f0f00f000f000f000f0000000000cccccccc00aaaaaaaaaaaaaa3333333300000000ffffffffff000000cc00cc00cc00cc00,0xa8a80000a8a80000fffff0f0f0f0f0f0ffff000000ff0000f0f0f0f000000000ffffffffff00ff00f000f000f000f000ffff0000f0f000000000cccccccccccc,0xff00ff000000ff00a0a00000a0a00000fff0fff00000000000f000f000f000f0fcfcfcfcf0f0f0f0a0a00000aaaa00004444ccccccccccccfafaf0f0f0f0f0f0,0xfcf00000fcf00000f0f00000ffff000000aa000000aa0000a8a8a8a8a8a8a8a8eeeecccceeeeccccaaa0aaa0aaa0aaa0fff0f0f0f0f0f0f03300330033003300,0xff0fff0f00000000fff00000f0f0000030303030f0f0f0f05555ffff0000000000f0f0f0f0f0f0f03330333033303330ffffffffccccccccff000000ffff0000,0xa0a0a0a0aaaaaaaaff550000555500005050f0f05050f0f000ff00ffff00ff00ff00ff00cc00cc00cccc000000000000ccccccccfcfcfcfc33303330fff0fff0,0xf0f0f0f0f0f0cc000000cc000000ffffffff303030300f0f00000f0f0000fff0f0f0fff0f0f0ffffffffaaaa0000aa000000aa0000005050f0f0f0f0f0f0,0xccffccff0000000033003300ff00ff00ff00ff003300330000f0f0f000f0f0f00f0f000000000000fff0000000000000ffaaff00aaaa000022220000aaaa0000,0x2222000022220000ffffff00ff00ff00ff00ff000f000f00fcfcfcfc0000000020202020aaaaaaaa00aa00aaaaaa00aaffff0000ff000000eeeecccccccccccc,0xff0000000a0a00000a0a0000ffff000033330000ff33333300000000ff0033003300330000ff000000ff0000ececccccececccccffcccccccccccccc,0xffccffccffccffcca8a00000a8a0000000cc00cc00cc00cc00a000a0aaaaaaaaffff00000f0f0000ccc0ccc0ccc0ccc0ffff0000555500000aaa0aaa0aaa0aaa,0x33330000ffff000000cc00cccccccccc00f000f0fff0fff0ffffcccccccccccc55550000ffff0000fc000000fc000000fcfc0000000000005500ff00ff00ff00,0x3333333333000000ff00ff005500ff005f5fffff00000000cccccccc0000ccccc0c0c0c0c0c0c0c0ff0f00000f0f0000fff0fff0fcf0fcf030f030f030f030f0,0xeeeecccc00000000ff30ff30303030300000fff0fff0fff000000000fcfcfcfcffffffffa0a0000000ff000000000000cccccccccc00cc00f0f0f0f0fff0fff0,0xcfcf0000000000005454fcfc5454fcfc0000ff000000ff00ffccccccffccccccfcccfcccfcccfcccfafaf0f0fafaf0f0afaf0f0faaaa0000cccccccccc000000,0xc0c0c0c0c0c0c0ca0a0aaaaaaaaaaaa2222aaaaaaaaaaaacfcfccccccccccccf0f0000000000000ff0f00000000000033333333cccccccccfcf0000cfcf0000,0xcc00cc0000000000cccccccc0c0c0c0c3333ffff0000000000fc00fcfcfcfcfcff00ff00aa000000ff55ffff0000000000f0fff0fff0fff0f0000000f0000000,0x33330000333300004444cccc4444cccc00f000f0f0f000f0aaaa000000aa00000f0f0f0ff0f0f0f05550fff05550fff0cccc0000ffff0000ff333333ff000000,0x3333000000000000fff0fff0f0f0fff030303030fcfcfcfcc0c0cccccccccccc0f0000000f000000eeeeccccaaaa0000cf00cf00cf00cf00ffaaff00ffaaff00,0xffffffff33003300ff33000000000000fcf0fcf0000000003f003f003f003f00ffaaff000000000055ffffff00000000ffffffffaa000000a0a00000aaaaaaaa,0xa000a0aaa0aaa0aa00aa00aa00aa000ccc0ccc0ccc0cccffccffcc00000000a8a0a8a0a8a0a8a0ff00ff00fff0fff000ffff00ff00ff00aaaa0000a0a00000,0xf000f00ff00ff00ffff0000cccc000020200000aaaa0000fcfcf0f0f0f0f0f00000fcfcfcfcfcfc0f0f0f0f0a0a0000f0f0f0f0a0a000003333333322220000,0xccff0000ccff0000ff330000ff3300008888000088880000aaa0a0a0aaa0a0a022aa22aaaaaaaaaa30300000ffff0000cccccccc00cc00cc3300000033000000,0x5500ff005500ff00ffffff00ffffff00fc00fc00fc00fc0000aa00aa00aa00aafcccccccfccccccc0f0fffff000000000f000f0000000000ccff000000000000,0xafaf0f0fa0a0000022202220aaa0aaa000ffffffff00ff00ff000000fff0f0f000c0cccccccccccc00a00000aaaa00005450fcf05450fcf00000fcf0fcf0fcf0,0xffffffff000000555fffff00000000fffcfffcf0f0f0f0fcf0000000000000444ccccc444ccccccccccccc88880000aa000000aaaa0000aaff00ff00000000,0xf00ff000f00ff0000a000a0a0a0a0a0ff33ff330000000000000000fff0fff000f00000ffff000022222222aaaa2222dddd00005555000000f000f0fcf0fcf0,0xffff00cc00cc00cc5555ffffaaaa0000f5f0fff0f5f0fff0afaf0f0f00000000fafaf0f000000000ff00000033000000fffafff0f0f0f0f000eecccc00eecccc,0xa800a8a8a8a8a8ccfcccfc00f000f00f0ff0f0f0f0f0f0a0a00000aaa00000f0f0fff0fff0fff0ff000f000f000f003300ff00ff00ff00ffff330033003300,0x220022aaaaaaaa0f0f0f0f0f000f00f0f0f0f0fcfcfcfcf0fcf0fcf0fcf0fcaa00000000000000fff0ff00f0f00000ccc00000ccc00000ffffffff00f000f0,0xddddffff0000000003ffffff0000000020202020a8a8a8a8ff00000000ff0000ff333333cc0000000000aaaa0000aaaa0fff00000fff0000000a000a0a0a0a0a,0xfcfc0000f0f00000ffff0000000f0000fff0fff0f5f0fff033ffffff00000000ffaaff00ff00ff00cc44cccccc44ccccbbbb333300000000bb003300bb003300,0xffffffffaaa00000ff000000cc00000000ff00ffcccccccc00ffffff00cccccc33333333ff00ff00ff303030ff303030ffff30303030303000fcfcfc00fcfcfc,0xfff00000cc00cc00ff00ff00a0a0a0a0aaa0aaa0000fffff00000000ff0f0f0f00000000fff0f0f000000000fcf0f0f0fcf0f0f0ff0000000f000000,0xfaaafaaafaaafaaaf0f0f0f0fffff0f0f0f00000fff00000f0fff0fff0f0f0f0ff0f0f0fff000000f000f000ff00ff00ff00ff00f000f000f0fff0ff00000000,0xf0000000f0f0f0f0f0fffffff0f0f0f0ffffffff0f000000ccff000000ff0000dfdf000055550000cceecccccceeccccfefefcfcf0f0f0f0f000f0f0f000f0f0,0xf0f0f0f0fafaf0f0faf0f0f0faf0f0f000a0aaaaaaaaaaaaffccccccff0000000ccccccc0cccccccffffffff3300000030f0f0f030f0f0f0ff5f000055550000,0xf5f50000f5f500000ff00ff00ff00ff0ff00ff00ffffff0033000000ffff0000ccccccccffffcccc0fff0fff0000000033ff33ff000000003f3f3f3f00000000,0xfffffff0f0f0f0ff0300000303000000fcfcfcfcfcfcfceeecccccaaa0000000ffffff00aa0000fff0fff05550fff0fdf0fff0fdf0fff0ff0f0000ff0f0000,0xf4f4fcfcf4f4fcfcdd00ff00dd00ff0033303330fcf0fcf0000cccccccccccccfc00000000000000ff0f0000000f0000fcccccccfcfcfcfcff000000f0f0f0f0,0x44440000cccc0000aa00ff000000ff0055ff0000ffff0000a0f000f0a0f000f0af000f00af000f005f00ff005f00ff004c4ccccc4c4cccccb0b03030b0b03030,0xfff0fff033303330fff0000033300000cc000000ff00ff00ffff000030300000fcfc000000fc0000ffff00000303000000ffffffaaaa000044cccccccccccccc,0xccffffffcccccccc00cccccc0000000000ff00ffff000000ffffffff00f0f0f000000000fff0f0f0ffffffff00ccccccfffffffff0000000ff000000ffcccccc,0xcccccccc4444cccc000ccccc000ccccc00f00000f0f0000000f00000fff00000ff0fff000f0f000000a000a0a8a0a8a000fc0000fcfc0000eeeecccccceecccc,0x3300ff003300ff000000ffccffccffccffcc00000000000030303030ff30ff30a0aa0000a0aa0000aa220000aa22000022aa000022aa0000ffffffff00aa0000,0x2020aaaaaaaaaaaaf0f0f0f000f000f0333333333300330000ffffff00f0f0f0ff000000f0000000ffff00f000f000f000ff00ff00cc00ccaaaa0000aa000000,0xf0f0000ffff0000a0aaa0aaaaaaaaaaff00ff000f000000fffffffff0f00000a0a0a0a0a8a8a8a800cc0000ffff000030303030ffff303030003000ff00ff00,0xfff0ff00fff0ff000aaaaaaa0aaaaaaac0f0c0f0c0f0c0f0ffccffcccccccccca0a0a0a0aaaaa0a033003300ff003300fcfcfcfcfcf0fcf0ff00ff00ffff0000,0x5550fff0fff0fff022eecccc22eeccccfffff0f0fffff0f0aaaaa0a0aaaaa0a0faf0faf0faf0faf0f0fff0f0f0fff0f0f000ff00f000ff00f0ff0000f0ff0000,0xffffffff5050f0f000000000fafaf0f0ffffffff4444cccc44ffccff0000000000000000eeeecccceeeecccc22220000cccfcccfcc000000ff30333033303330,0xfcf0fcf04444cccc4c4cccccff550000ffff000055000000ff000000ffffffff5500ff00ffaaff0000aa0000ffaa000000000000faf0f0f0f0f0f0f0,0xf0fff000f0f0f05550fff05050f0f0aaa00000a0a00000a0aa0000aaaa0000fff0fff000f0fff0ccee0000eeee0000ccffccffcc00000000220000aaaa0000,0xff0000ff00000000a0a0a0aaaaaaaaa0a00000aaa0aa00aaa00000aaaaaaaa30303030fcf0fcf03333cccccccccccc00aaffff00000000fff50000f5f50000,0xaa000000ff00ff00aaa000000000000000aa0000000000000a0a0000000000008888000000000000f0faf0f0f0faf0f000000000aa000000ffffffff22220000,0xcc000000cccccccc0033333300000000f0ffffff00000000ffffffffcc000000fff0f0f0ff000000ffff0f000f000f00aaaa000022220000cc000000ffff0000,0x20202020aaaa2020cf00cf0000000000ff00ff00030003000f0f0f000f000f00ff00fff0fff0fff03030f0f0f0f0f0f0000f0f0f0000000000f0f0f000000000,0xf00000f0f000000ff0000ccff000000c000c0cccccccc00f000f0ccfcccfc020202020a0a0a0a0f0f0f0f0c0c0c0cff00ff00cc000000f3f0f3f0f3f0f3f0,0xfcf0fcf0f0f0f0f000000000aa00aa00f0000000ff000000f0f0ffff00000000f0f00000fff0ff00f0000000ff00ff0000f000f0ffff00f000a000a0aaaa00a0,0x50f050f050f050f0eecceecceecceecc0a00ff000a00ff00f000f000000000003300330000000000ff00ffff00000000000000000f000f00f0f0f0f00000f0f0,0xecccccececcccc00aaaaaa00aaaaaa00ff00f000ff00f044cc44cc44cc44ccff0fff00ff0fff003000300030003000a000a000a000a000f0c0f0c0f0c0f0c0,0x20202020a8a0a8a000cccccccc00ccccff3333333300000000ccccccfcfcfcfcff54fffc5454fcfcbbb03330333033300044ccccccccccccfff0fff0a0a00000,0x44ffccff4444ccccbbbb3333bb003300eeee000000000000eeeecccc00ee00cc0000cccc8888cccc22202220a8a0a8a0ececcccca8a00000fff0303030303030,0xffaa0000ff000000f5f50000ffff000077770000ffff0000cceecccc00aa0000ff50fff05050f0f0f5ffffff00000000ffa0ff00a0a00000af0f0f0faa000000,0xa80000a8a800000055ffff00000000fcfcfcfcf4f4fcfcff00ff00aaaa000000ff00ffaaaa0000aaffffffaaaa00008888cccc0000ccccf0faf0f0f0f0f0f0,0xffffff00303030cfcf000000cf000030ffffff00000000fcfc00fc00fc00fcfc000000fcfcfcfcff03030300000000ff000000fffcfcfc00fcfcfc00000000,0xfffcf0f0f0f0f0f0ffff0000030f00003030ff30ff30ff30ff3000003030000030ffffff30303030ff30303030303030ff3030300000000000cfcfcf00000000,0xcccc00003333000022200000aaa00000fdfd0000f5f50000cceecccceeeecccc4c4ccccc4444cccc3333ffffff00ff003330fff0fff0fff033ffffff33003300,0xcccccccc88800000444ccccccccccccc3333ff33ff00ff00a0a00000a8a80000ff0000003333000000ffffffcccccccccccc000000ff0000cccf0000000f0000,0x33ffffff330000005f00ff005500ff0000cccccc0ccccccc5f55ffff00000000fff03330333033300ff0fff00ff0fff000a00000aaa00000ffa0ff00aaa00000,0xf0fff0f0f0f0f0ff5f00005f5f0000fff000f0fff0f0f00ccccccc0c0c0c0cf0303030f0f0f0f0f0fcfcfcf0f0f0f0fff0fff000f0f0f0ccff00ffcc000000,0xffcccccccccccc3333ff00ff00ff0000ffccffcccccccccfcfcccccccfcccc5050f0f05550fff055550000ff550000fff000f0f0f0f0f00000fff0f0f0f0f0,0xcccceeeeccccee00cc00ee00cc00fff3333300000000aaa22222aaa22222ccc00000000000000300ff00ff00ff003030333033303330fff0fcf0fcf0fcf0,0x3f3f000000000000ffffc0c0c0c0c0c0ffff0000c0c00000ff00ff00ffaaff0000ff00ff00aa00000000ff00ffaaff000a0000000a000000fa00f000fa00f000,0xffff000033000000ffff000000cc0000ffff00000033000033ff000000000000ffffcc00cc00cc00ffff0000cc000000cf000000cf000000fcfcfcfc00fc00fc,0xffff000000f0000000000000aaa0000088800000888000000fff000000000000fffff000f000f000ffff0000f0000000cc000000ff000000ccff00ff00000000,0xfffffff00000000ccffffff000000000000ff000f00ff00f0ff00000000000000000f000f000f000f00000000000000ffff0000f0ff0000ffff00000f000000,0xff00cc00cc00cc0000cccccc0000cccccc000000cccc00000f0f0000000f0000f0f0000000f00000aaaa0000ffaaff000000cccc00cccccccccc0000cc000000,0xc0c00000ffff0000f0fff0f0f0f0f0f0f0f000f000f000f0f000ff00ff00ff00ff00f000f000f0000f00ff00ff00ff00cc00ff00ff00ff00f0f0fcfcfcfcfcfc,0x220022aaaa002200330000ffff000000300030f0f0f0f00022aaaaaaaaaaaa0000fcf00000fcf0000000000a0a0a0a20aa20aaaaaaaaaa02aa02aaaaaaaaaa,0x33300000fff0000033ff33ffff00ff0033000000ff0000000022002200aa00aa22002200aa00aa0020202020a0a0a0a0fcf0fff0fcf0fff0a8a8a0a0a8a8a0a0,0xfcf0fcfcfcf0fcfcf0f000000f0f0000f0ff0000ffff0000cc0ccc0c00000000f0000000ffff00000088008888888888f0f00000fcfc000000f000f030f030f0,0xf050f05050505050f0faf0fafafafafa0022002222222222cceecceeeeeeeeeeccff0000ffff0000c0f0c0f0f0f0f0f0f3f0f3f0f0f0f0f030f030f0f0f0f0f0,0xffffffff00cc00cc00000000ffccffccffcc0000ffcc0000ffffffffcc00cc00ffffffffc0c0c0c0a0a0aaa0aaa0aaa03030303030f030f00aaa0aaaaaaaaaaa,0xcc00ccffff00ccffccffcc0000ffcc33ff000033ff0000f300f300f300f3000c000c000c000c00fc00fc0000000000ffffffff0f000f00fffffffff000f000,0xaa0000aaaaaaaacc00cccccc00ccccc0ccc0ccc0ccc0ccffffffff0f0f0000ffccffccff00ff00cc00ff00cc00ff00fcfcf0f0fcfcf0f033003300ffff3300,0xa2a0a2a0a2a0a2a00a0f0f000a0f0f0a000f0f0a000f0f0fff5ff00fff5ff000aa00aa00aa00aa00eee0ccc0eee0ccc8888888888888888fcfcfcfcf0f0fcfc,0x55ff000055ff0000f500f500f500f500ff0aff0aff0aff0acececececececece0aaa0a0a0aaa0a0afaaafafafaaafafa8aaa8aaa8aaa8aaaeccceccceccceccc,0xa0a0a0a0a0a0a0a02222222222222222cfcfcccccfcfcccc00f0000000f00000aa0aaa0aaa0aaa0a00fc00fc00fc00fcff550000ff550000f050f050f050f050,0xff00ffaaff00ffaacccc4444cccc4444000000aa000000aaffff00aaffff00aa0000aa000000aa00ffffaa00ffffaa0000ffff0000ffff000a0a0a0a0a0a0a0a,0x3333330033333300cccccc00cccccc00aaaaaa00aaaaaa00ff00f000ff00f000ffff0f00ffff0f00a0aaa0aaa0aaa0aa0000fff00000fff0ff005500ff005500,0xeecccc000000000055ffffaaaa00000000f0f00000f0f055005500550055005050505050505050ffffcc00ffffcc00aa00aaaaaa00aaaaaaaa00aaaaaa00aa,0xccee000000aa000044eecccccceeccccffaaff0000aaff0000aaff00ffaaff00ee000000eeeecccc00eecccceeeeccccff11333300000000ff000000ffeecccc,0xaaeecccc00cccccc5450fcf0fcf0fcf005050f0f0a0a00004444cccc8888000055aaff00ff00ff0044eecccccccccccc00aacccccceeccccffaa000000aa0000,0xa0f0f0f0a0a0000a0f0f0f0a0a00000223333332222000088cccccc88880000fc54fcfc5454fcfc00ccccccaaeecccc00cccccc88ccccccff00ffffaaaa0000,0xa800a8a8a800a8ff5700005757000000a8a8a8a8a8a8a8ccecccccececcccc00aaff00aaaa000000aaff0000aa0000aaaf0f0faaaa0000aaeeccccaaaa0000,0xa8a8a8aaaaaaaafc5400005454000000aa00aaa8aa00aa02aaaaaaaaaaaaaa000cfcfcfcfcfcfc0300fff0fff0fff0fcccccccfc00000020200000a8a80000,0xddd0000055500000dddf0000555f00002220fff0aaa0fff02220aaa0aaa0aaa0aa202020aaaaaaaa00a8aaaaa8a8aaaa00a8fcfca8a8fcfc03ab0000abab0000,0xa0fff0aaa0fff000a000a0aaa000a022202220aaa0222000a0aaa0aaa0aaa022a022a0aaa0aaa0ff5f0000555f0000222aaaaaaaaaaaaa2220aaaaaaa0aaaa,0x3333333300000000a000a0aaa0a0a000a0a0a0aaa0a0a022222222aaa22222aaa0aa00aaa00000ff0cffcc000ccccc00a0aaaaaaa0aaaaff50000055500000,0xffffcccc4444cccc44440000ffff0000ffff00002222000000ee00cceeeecccceeeecccc4444ccccaaa000a0aaa0a0a0f00f0f0ff0f0f0f0cc333333cccccccc,0x5050f0f0ff50fff05050f0f0fafaf0f00000f0f0fafaf0f0fafaf0f000fa00f000fa00f0fafaf0f0ffff0000a0a00000a0a00000ffa0ff005f5f000000000000,0xaa0000cceeccccff55000000000000ffaaff005500ff00ffff0000aa000000aaff00ffaa00000055ffffff50f0f0f0faf0f0f000000000fffff0f05050f0f0,0xaa22000000000000aaee00cc00cc00cccc44ccccccccccccc4c4ccccccccccccf8f8f0f0f0f0f0f0ffffff005500ff0055000000ffff0000ffff000000aa0000,0xcc00ccaaee00cc0000ff00aa00ff00ff00000055000000ff000000ffaa0000cccc000044440000ff000000aa000000aaaa0000ff00ff005555ffffff00ff00,0xa8a80000a0a000000022000000aa0000020200000a0a000000880000aaaa0000aaaa00000088000088000000aaaa0000aaaa000088000000ff55ffffff000000,0x80800000888800000a000000aaaa0000aaaa0000a0aa0000aaaa00000a000000aaaa0000000a0000000a0000aaaa000000aa000088aa000088aa000000aa0000,0x30300000fcfc00004444cccccc44ccccf050f0f05050f0f0000a00000a0a0000f0faf0f0fafaf0f000a00000a0a000000022000022220000a0000000aa000000,0xffcfcfcfff000000df00df005500550020002000aa00aa0000cf0000cfcf000000fc00fcfcfc00fcfc54fc545454545400aa00aaa8aaa8aaff00ff000300ff00,0xffdd000055550000ccf0ccf0fcf0fcf0fff0fff030f030f0ff30ff303030ff3030300000ff300000008a008a8a8a8a8a30303030ff303030cfcfcfcfcf000000,0x33330000cccc0000cc00cc003300330033003300cc00cc0033330000ff00000022222222aa00aa00020222220a0aaaaa22022202aa0aaa0afff0fff0fcf0f0f0,0xccccccccccc00000aaaaaaaaaaa00000fff0ff00fff0000033f033f0fff0fff0a0a00000a8a8888800f000f0ccf0ccf000ff0000cccc000000aa00aa88888888,0xa0aa0000aaaaaaaa22a222a2aaaaaaaacc4ccc4c44444444008000808888888800f000f0fff000f033303330fff03330222a222aaaaaaaaacccccccc000ccccc,0xfff0fff0fff0f0f0000a00aa0a0aaaaa5f00ff0055005500a0000000aa00aa004c4ccccc444444448080000088888888a0aa00aaaaaaaaaaa0aaaaaaaaaaaaaa,0xfffffff0f0000000ff0f0f00ff0f0f0ccffffffcc00000033cccccc33cccccca0aa00aaaaaa00aaf000f0000f000f00c0c0c0c00c0c0c0c00a000aaa0a0aaaa,0xf0f0f0f0faf0faf0aaa0a0a0aaaaaaaaaa222222aaaaaaaa00aaaaaa00000000000a0a0a0a0a0a0a00a0a0a0a0a0a0a000f000f0fff0f0f000f0f0f0fff0f0f0,0xfaf0000afaf0000f0fa0000fafa0000ff00ff005f005f0030b030b0b0b0b0b0fcf4fcf4f4f4f4f4ff00ff00dd00dd00cceeccee0000000000aa00aaaa00aa00,0xa0a0aaaaaaa0aaaacc00cc0000cc00cc00cc00cccc00cc000ff00ff0f0f0f0f033cc33cccccccccc00aa00aa0000aaaa00a0f0f0a0a0f0f0fff5f0f0f5f5f0f0,0xfcfc0000c0c0c0c0ffffc0c000000000ffaaff00000000000a0a0000000a000a0a0a000a00a000a0a0a000a0a0a0a8a8a8a8a8a8aa222222aaaa2222,0xcc00cc00ffffcc00f0f0f0f0fcf0fcf0ff00ff0030003000ff00ff000c000c00a2a2a2a2aaaaaaaafcfcfcfc0000fcfc03030000ffff000003000300ff00ff00,0xfcfcccccf0f0000033000000ff00ff0022220000aaaaaaaaff00ff0033000000ff00ff003300ff00fcfcf0f000000000ffccffcc33003300ffccffcc00cc00cc,0xfff0fff00000fff0000f0000ffff0000ccc0ccc000000000fffffffffff00000f000f000fffff00000ff0000ccffccccf0f00000fcfcccccccffcccc00ff0000,0xf000000ff00ff00cccccccc0c0c0000ffff0f0ff0f00000ff00ff00f00000000f00ff00000000000f000000ffff0000cccccccc0c000c000f00ffff00000000,0x30303030f0f03030cc00cc00ff00cc0088aa88aaaaaaaaaacc44cc4444444444ffffff0000ff00000f00ff000000ff005f5f0000555500000f000000ff000000,0xf3f3f3f300000000000000000c0c0c0cffffffff0c0c0c0c0c0c0c0c00000000f3f30000f3f300000c0c00000c0c00003f3f00003f3f0000f000f000ff00f000,0xf0f0f0f030303030ccccffff00000000ffffffff33330000f3f3f0f0f3f3f0f000000000cccc0000ffffffffcccc00000f0c0f0c0f0c0f0c00000000cc00cc00,0xccccccccc0c0c0c00c0c0c0ccccccccc000000000f0f0000c0c0ccccc0c0cccc0c0ccccc0c0ccccccc0ccc0ccc0ccc0cf3f3f3f3f0f0f0f0ff00ff00ffccffcc,0xcc00cc00ccccccccccccccccffccffccffffffff00ff0000c0c0c0c0cccccccc]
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
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[1,2],[0,3])
theorem s0_tp:TabsP true s0_R s0_T s0_t:=mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide+kernel)
def s0_PM:List Nat:=[2,4]
def s0_QM:List Nat:=[1,8]
def s0_C16:=toC16 s0_t.cuts
theorem s0_cfg:DagCfg true s0_R s0_T s0_E s0_t 0 3 4 5 15 s0_PM s0_QM s0_C16:=mkDagCfg s0_B s0_tp (by decide+kernel)
def s0_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s0s:=Packed.states g_in2 g_bank 11
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 1 [31]
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nx:=[]) (s0h 0 3 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl (by decide+kernel)
theorem s0_L:LowN true s0_R s0_T 3:=lowSearch s0_B s0_l_2 (by decide+kernel)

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
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[1,3,5,6],[0,2,4,7])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide+kernel)) (by decide+kernel)
def s1_PM:List Nat:=[2,8,32,64]
def s1_QM:List Nat:=[1,4,16,0x80]
def s1_C16:=toC16 s1_t.cuts
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 1 15 16 0x1111 0xffff s1_PM s1_QM s1_C16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s1s:=Packed.states g_in3 g_bank 11
def s1h:=Packed.hints s1_code
def s1_d_3:=s1s 1 [63]
theorem s1_l_3:LevelN true s1_T 3 s1_d_3:=levelStep_fast (nx:=[]) (s1h 0 4 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl (by decide+kernel)
theorem s1_L:LowN true s1_R s1_T 4:=lowSearch s1_B s1_l_3 (by decide+kernel)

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
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[1,2,3,4,5],[0,6,7])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide+kernel)) (by decide+kernel)
def s2_PM:List Nat:=[2,4,8,16,32]
def s2_QM:List Nat:=[1,64,0x80]
def s2_C16:=toC16 s2_t.cuts
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 1 7 8 0x1249 0x7fff s2_PM s2_QM s2_C16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s2s:=Packed.states g_in3 g_bank 11
def s2h:=Packed.hints s2_code
def s2_d_3:=s2s 1 [63]
theorem s2_l_3:LevelN true s2_T 3 s2_d_3:=levelStep_fast (nx:=[]) (s2h 0 4 [0]) s2_cfg (LevelN_nil true s2_T 2) rfl (by decide+kernel)
theorem s2_L:LowN true s2_R s2_T 4:=lowSearch s2_B s2_l_3 (by decide+kernel)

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
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[1,2,3,5,6],[0,4,7])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide+kernel)) (by decide+kernel)
def s3_PM:List Nat:=[2,4,8,32,64]
def s3_QM:List Nat:=[1,16,0x80]
def s3_C16:=toC16 s3_t.cuts
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 1 7 8 0x1249 0x7fff s3_PM s3_QM s3_C16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s3s:=Packed.states g_in3 g_bank 11
def s3h:=Packed.hints s3_code
def s3_d_3:=s3s 1 [63]
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nx:=[]) (s3h 0 4 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl (by decide+kernel)
theorem s3_L:LowN true s3_R s3_T 4:=lowSearch s3_B s3_l_3 (by decide+kernel)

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
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide+kernel)) (by decide+kernel)
def s4_PM:List Nat:=[4,8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def s4_QM:List Nat:=[1,2,16,0x100,0x200,0x4000,0x8000]
def s4_C16:=toC16 s4_t.cuts
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 4 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s4_PM s4_QM s4_C16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65539,2)) else (bif bt v 1 then (1,2) else (0,2)))
def s4s:=Packed.states g_in4 g_bank 11
def s4h:=Packed.hints s4_code
def s4_d_5:=s4s 1 [0x7f]
theorem s4_l_5:LevelN true s4_T 5 s4_d_5:=levelStep_fast (nx:=[]) (s4h 6 7 [0x1392]) s4_cfg (LevelN_nil true s4_T 4) rfl (by decide+kernel)
theorem s4_L:LowN true s4_R s4_T 6:=lowSearch s4_B s4_l_5 (by decide+kernel)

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
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[3,5],[0,1,2,4,6,7])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide+kernel)) (by decide+kernel)
def s5_PM:List Nat:=[8,32]
def s5_QM:List Nat:=[1,2,4,16,64,0x80]
def s5_C16:=toC16 s5_t.cuts
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 1 63 64 65 0xfff s5_PM s5_QM s5_C16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s5s:=Packed.states g_in3 g_bank 11
def s5h:=Packed.hints s5_code
def s5_d_3:=s5s 1 [63]
theorem s5_l_3:LevelN true s5_T 3 s5_d_3:=levelStep_fast (nx:=[]) (s5h 0 4 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl (by decide+kernel)
theorem s5_L:LowN true s5_R s5_T 4:=lowSearch s5_B s5_l_3 (by decide+kernel)

def s6_T:Nat:=0x2c2c2c2c2c2c2c2c
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s6_B s0_B s0_L (by decide+kernel)
def s6_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=by
 intro s hs;simp only [s6_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s6_s_0
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[2,3,5],[0,1,4,6,7])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide+kernel)) (by decide+kernel)
def s6_PM:List Nat:=[4,8,32]
def s6_QM:List Nat:=[1,2,16,64,0x80]
def s6_C16:=toC16 s6_t.cuts
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 1 31 32 0x421 0x7fff s6_PM s6_QM s6_C16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s6s:=Packed.states g_in3 g_bank 11
def s6h:=Packed.hints s6_code
def s6_d_3:=s6s 1 [63]
theorem s6_l_3:LevelN true s6_T 3 s6_d_3:=levelStep_fast (nx:=[]) (s6h 0 4 [0]) s6_cfg (LevelN_nil true s6_T 2) rfl (by decide+kernel)
theorem s6_L:LowN true s6_R s6_T 4:=lowSearch s6_B s6_l_3 (by decide+kernel)

def s7_T:Nat:=0x28cc28cc28cc28cc
def s7_R:List Nat:=[0,1,2,3]
def s7_E:List (Nat×Nat×Nat):=[(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s7_B s5_B s5_L (by decide+kernel)
theorem s7_s_1:SliceProp true s7_R s7_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s7_B s1_B s1_L (by decide+kernel)
theorem s7_s_2:SliceProp true s7_R s7_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s7_B s6_B s6_L (by decide+kernel)
def s7_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s7_s_0
 · exact s7_s_1
 · exact s7_s_2
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[2,3,6,7,11,13],[0,1,4,5,8,9,10,12,14,15])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[4,8,64,0x80,0x800,0x2000]
def s7_QM:List Nat:=[1,2,16,32,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def s7_C16:=toC16 s7_t.cuts
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 3 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s7_PM s7_QM s7_C16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (0,1))
def s7s:=Packed.states g_in4 g_bank 11
def s7h:=Packed.hints s7_code
def s7_d_5:=s7s 1 [0x7f]
theorem s7_l_5:LevelN true s7_T 5 s7_d_5:=levelStep_fast (nx:=[]) (s7h 4 6 [36]) s7_cfg (LevelN_nil true s7_T 4) rfl (by decide+kernel)
theorem s7_L:LowN true s7_R s7_T 6:=lowSearch s7_B s7_l_5 (by decide+kernel)

def s8_T:Nat:=0xae00ae00ae00ae0
def s8_R:List Nat:=[0,1,2,3]
def s8_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
theorem s8_s_0:SliceProp true s8_R s8_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s8_B s0_B s0_L (by decide+kernel)
theorem s8_s_1:SliceProp true s8_R s8_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s8_B s6_B s6_L (by decide+kernel)
def s8_Z:List SliceD:=[(0x2222222222222222,3,[2,3],false),(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=by
 intro s hs;simp only [s8_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s8_s_0
 · exact s8_s_1
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[5,6,7,9,11],[0,1,2,3,4,8,10,12,13,14,15])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide+kernel)) (by decide+kernel)
def s8_PM:List Nat:=[32,64,0x80,0x200,0x800]
def s8_QM:List Nat:=[1,2,4,8,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s8_C16:=toC16 s8_t.cuts
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 2 0x7ff 0x800 0x100200400801 0x7fffffffffffff s8_PM s8_QM s8_C16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65544,3) else (65541,3)) else (65537,2)) else (0,1))
def s8s:=Packed.states g_in4 g_bank 11
def s8h:=Packed.hints s8_code
def s8_d_3:=s8s 3 [0x256847e80385d]
theorem s8_l_3:LevelN true s8_T 3 s8_d_3:=levelStep_fast (nx:=[]) (s8h 0 5 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl (by decide+kernel)
def s8_x_3:=toC256 s8_d_3
def s8_d_4:=s8s 4 [0x4a1a008151f]
theorem s8_l_4:LevelN true s8_T 4 s8_d_4:=levelStep_fast (nx:=s8_x_3) (s8h 10 5 [0x3111]) s8_cfg s8_l_3 rfl (by decide+kernel)
def s8_x_4:=toC256 s8_d_4
def s8_d_5:=s8s 1 [0x7f]
theorem s8_l_5:LevelN true s8_T 5 s8_d_5:=levelStep_fast (nx:=s8_x_4) (s8h 4 5 [0xfc]) s8_cfg s8_l_4 rfl (by decide+kernel)
theorem s8_L:LowN true s8_R s8_T 6:=lowSearch s8_B s8_l_5 (by decide+kernel)

def s9_T:Nat:=0x2e2e2e2e2e2e2e2e
def s9_R:List Nat:=[0,1,2]
def s9_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
def s9_Z:List SliceD:=[]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=fun _ h=>by cases h
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[1,2,3,5],[0,4,6,7])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide+kernel)
def s9_PM:List Nat:=[2,4,8,32]
def s9_QM:List Nat:=[1,16,64,0x80]
def s9_C16:=toC16 s9_t.cuts
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 0 15 16 0x1111 0xffff s9_PM s9_QM s9_C16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s9s:=Packed.states g_in3 g_bank 11
def s9h:=Packed.hints s9_code
def s9_d_2:=s9s 1 [63]
theorem s9_l_2:LevelN true s9_T 2 s9_d_2:=levelStep_fast (nx:=[]) (s9h 0 3 [0]) s9_cfg (LevelN_nil true s9_T 1) rfl (by decide+kernel)
theorem s9_L:LowN true s9_R s9_T 3:=lowSearch s9_B s9_l_2 (by decide+kernel)

def s10_T:Nat:=0xacacacacacacacac
def s10_R:List Nat:=[0,1,2]
def s10_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
def s10_Z:List SliceD:=[]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=fun _ h=>by cases h
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[2,3,5,7],[0,1,4,6])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide+kernel)
def s10_PM:List Nat:=[4,8,32,0x80]
def s10_QM:List Nat:=[1,2,16,64]
def s10_C16:=toC16 s10_t.cuts
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 0 15 16 0x1111 0xffff s10_PM s10_QM s10_C16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s10s:=Packed.states g_in3 g_bank 11
def s10h:=Packed.hints s10_code
def s10_d_2:=s10s 1 [63]
theorem s10_l_2:LevelN true s10_T 2 s10_d_2:=levelStep_fast (nx:=[]) (s10h 0 3 [0]) s10_cfg (LevelN_nil true s10_T 1) rfl (by decide+kernel)
theorem s10_L:LowN true s10_R s10_T 3:=lowSearch s10_B s10_l_2 (by decide+kernel)

def s11_T:Nat:=0x8b808b808b808b8
def s11_R:List Nat:=[0,1,2,3]
def s11_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s11_B s9_B s9_L (by decide+kernel)
theorem s11_s_1:SliceProp true s11_R s11_T (0xff00ff00ff00ff,3,[0,2,1],false):=mkSlice (w:=0) s11_B s10_B s10_L (by decide+kernel)
def s11_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false),(0xff00ff00ff00ff,3,[0,2,1],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s11_s_0
 · exact s11_s_1
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[8,16,32,0x80,0x800]
def s11_QM:List Nat:=[1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s11_C16:=toC16 s11_t.cuts
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 2 0x7ff 0x800 0x100200400801 0x7fffffffffffff s11_PM s11_QM s11_C16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65537,1))
def s11s:=Packed.states g_in4 g_bank 11
def s11h:=Packed.hints s11_code
def s11_d_3:=s11s 2 [0xd03d64dd]
theorem s11_l_3:LevelN true s11_T 3 s11_d_3:=levelStep_fast (nx:=[]) (s11h 0 5 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl (by decide+kernel)
def s11_x_3:=toC256 s11_d_3
def s11_d_4:=s11s 1 [0x7f]
theorem s11_l_4:LevelN true s11_T 4 s11_d_4:=levelStep_fast (nx:=s11_x_3) (s11h 3 5 [22]) s11_cfg s11_l_3 rfl (by decide+kernel)
theorem s11_L:LowN true s11_R s11_T 5:=lowSearch s11_B s11_l_4 (by decide+kernel)

def s12_T:Nat:=0xeacaeacaeacaeaca
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
def s12_Z:List SliceD:=[]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=fun _ h=>by cases h
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide+kernel)
def s12_PM:List Nat:=[2,8,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def s12_QM:List Nat:=[1,4,16,32,0x100,0x400,0x1000]
def s12_C16:=toC16 s12_t.cuts
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 0 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s12_PM s12_QM s12_C16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s12s:=Packed.states g_in4 g_bank 11
def s12h:=Packed.hints s12_code
def s12_d_3:=s12s 1 [0x7f]
theorem s12_l_3:LevelN true s12_T 3 s12_d_3:=levelStep_fast (nx:=[]) (s12h 0 3 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl (by decide+kernel)
theorem s12_L:LowN true s12_R s12_T 4:=lowSearch s12_B s12_l_3 (by decide+kernel)

def s13_T:Nat:=0x88ba88ba88ba88ba
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
def s13_Z:List SliceD:=[]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=fun _ h=>by cases h
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide+kernel)
def s13_PM:List Nat:=[2,8,16,32,0x80,0x800,0x8000]
def s13_QM:List Nat:=[1,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s13_C16:=toC16 s13_t.cuts
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 0 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s13_PM s13_QM s13_C16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s13s:=Packed.states g_in4 g_bank 11
def s13h:=Packed.hints s13_code
def s13_d_3:=s13s 1 [0x7f]
theorem s13_l_3:LevelN true s13_T 3 s13_d_3:=levelStep_fast (nx:=[]) (s13h 0 3 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl (by decide+kernel)
theorem s13_L:LowN true s13_R s13_T 4:=lowSearch s13_B s13_l_3 (by decide+kernel)

def s14_T:Nat:=0xae0fbc00ae0fbc0
def s14_R:List Nat:=[0,1,2,3,4]
def s14_E:List (Nat×Nat×Nat):=[(0,10,11),(1,4,6),(2,2,6),(3,0,8),(4,5,21)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0x2020202020202020,3,[3,4],false):=mkSlice (w:=5) s14_B s0_B s0_L (by decide+kernel)
theorem s14_s_1:SliceProp true s14_R s14_T (0x2222000022220000,3,[2,3],false):=mkSlice (w:=17) s14_B s0_B s0_L (by decide+kernel)
theorem s14_s_2:SliceProp true s14_R s14_T (0x3030303030303030,4,[0,3,4],false):=mkSlice (w:=4) s14_B s6_B s6_L (by decide+kernel)
theorem s14_s_3:SliceProp true s14_R s14_T (0x8888888888888888,4,[2,3,4],false):=mkSlice (w:=3) s14_B s3_B s3_L (by decide+kernel)
theorem s14_s_4:SliceProp true s14_R s14_T (0xcccc0000cccc0000,4,[0,2,3],false):=mkSlice (w:=18) s14_B s6_B s6_L (by decide+kernel)
theorem s14_s_5:SliceProp true s14_R s14_T (0x5555555555555555,5,[2,1,3,4],false):=mkSlice (w:=0) s14_B s11_B s11_L (by decide+kernel)
theorem s14_s_6:SliceProp true s14_R s14_T (0xffff0000ffff,4,[3,2,1,0],false):=mkSlice (w:=0) s14_B s12_B s12_L (by decide+kernel)
theorem s14_s_7:SliceProp true s14_R s14_T (0xa0a0a0a0a0a0a0a0,4,[1,3,4],false):=mkSlice (w:=5) s14_B s2_B s2_L (by decide+kernel)
theorem s14_s_8:SliceProp true s14_R s14_T (0xffff0000ffff0000,6,[0,1,2,3],false):=mkSlice (w:=16) s14_B s8_B s8_L (by decide+kernel)
theorem s14_s_9:SliceProp true s14_R s14_T (0x555500005555,3,[2,3,1],false):=mkSlice (w:=0) s14_B s10_B s10_L (by decide+kernel)
theorem s14_s_10:SliceProp true s14_R s14_T (0xcc00cc00cc00cc00,3,[0,2,4],false):=mkSlice (w:=10) s14_B s9_B s9_L (by decide+kernel)
theorem s14_s_11:SliceProp true s14_R s14_T (0xff00ff00ff00ff00,4,[4,2,1,0],true):=mkSlice (w:=8) s14_B s13_B s13_L (by decide+kernel)
theorem s14_s_12:SliceProp true s14_R s14_T (0x3333333333333333,6,[0,3,2,4],false):=mkSlice (w:=0) s14_B s7_B s7_L (by decide+kernel)
theorem s14_s_13:SliceProp true s14_R s14_T (0xaaaaaaaaaaaaaaaa,6,[1,3,2,4],false):=mkSlice (w:=1) s14_B s4_B s4_L (by decide+kernel)
theorem s14_s_14:SliceProp true s14_R s14_T (0x5050505050505050,3,[1,3,4],false):=mkSlice (w:=4) s14_B s9_B s9_L (by decide+kernel)
def s14_Z:List SliceD:=[(0x2020202020202020,3,[3,4],false),(0x2222000022220000,3,[2,3],false),(0x3030303030303030,4,[0,3,4],false),(0x8888888888888888,4,[2,3,4],false),(0xcccc0000cccc0000,4,[0,2,3],false),(0x5555555555555555,5,[2,1,3,4],false),(0xffff0000ffff,4,[3,2,1,0],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0x555500005555,3,[2,3,1],false),(0xcc00cc00cc00cc00,3,[0,2,4],false),(0xff00ff00ff00ff00,4,[4,2,1,0],true),(0x3333333333333333,6,[0,3,2,4],false),(0xaaaaaaaaaaaaaaaa,6,[1,3,2,4],false),(0x5050505050505050,3,[1,3,4],false)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s14_s_0
 · exact s14_s_1
 · exact s14_s_2
 · exact s14_s_3
 · exact s14_s_4
 · exact s14_s_5
 · exact s14_s_6
 · exact s14_s_7
 · exact s14_s_8
 · exact s14_s_9
 · exact s14_s_10
 · exact s14_s_11
 · exact s14_s_12
 · exact s14_s_13
 · exact s14_s_14
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(8,[(0,2,3)]),(8,[(2,2,3)]),(12,[]),(13,[]),(8,[(3,2,3)]),(8,[(1,2,3)]),(14,[]),(8,[(0,2,3),(3,4,0)]),(8,[(1,2,3),(0,4,0)]),(8,[(2,2,3),(3,2,3)])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[6,7,8,9,11,12,13,14,15,21,22,23,25,27],[0,1,2,3,4,5,10,16,17,18,19,20,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[64,0x80,0x100,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def s14_QM:List Nat:=[1,2,4,8,16,32,0x400,0x10000,0x20000,0x40000,0x80000,0x100000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s14_C16:=toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 22 0x3ffff 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s14_PM s14_QM s14_C16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (58,9) else (57,9)) else (79,8)) else (bif bt v 7 then (60,8) else (59,8))) else (bif bt v 6 then (20,7) else (19,7))) else (bif bt v 5 then (bif bt v 6 then (16,7) else (11,7)) else (65540,6))) else (bif bt v 4 then (bif bt v 5 then (65539,6) else (65538,6)) else (bif bt v 5 then (17,6) else (15,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (14,6) else (6,6)) else (65544,5)) else (bif bt v 4 then (65542,5) else (13,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (12,5) else (9,5)) else (bif bt v 4 then (8,5) else (7,5))) else (bif bt v 3 then (65541,4) else (65537,4)))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65536,4) else (2,4)) else (1,3)) else (0,2)))
def s14s:=Packed.states g_in5 g_bank 11
def s14h:=Packed.hints s14_code
def s14_d_4:=s14s 8 [0x29d5974d462d049ccf53929d4d462f436224eb933b0e15aacabb]
theorem s14_l_4:LevelN true s14_T 4 s14_d_4:=levelStep_fast (nx:=[]) (s14h 0 25 [0]) s14_cfg (LevelN_nil true s14_T 3) rfl (by decide+kernel)
def s14_x_4:=toC256 s14_d_4
abbrev s14L5:=LevelN true s14_T 5
theorem s14g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s14_T 4 22 0x3ffff 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s14_PM s14_QM s14_C16 s14_x_4 Wp hs=true):s14L5 Wp:=levelStep_fast (nx:=s14_x_4) hs s14_cfg s14_l_4 rfl h
def s14d5_0:=s14s 32 [0x8a8dabded4d0da9faaf5e5418b63ca8f97fa24e1c29d911a0a097ba0f526fa8bc8939f9a1684f7503853d0b9215f1ef47f8070a7b50ced373f159f4077870a7a193753b2ed6742cd8fcfbcef50fb53b3eb459929f4f9f5bf]
set_option maxHeartbeats 0 in
theorem s14l5_0:s14L5 s14d5_0:=s14g5 (s14h 30 25 [0x424a4642442564609092a2122db9d0554a4a95]) (by decide+kernel)
def s14d5_1:=s14s 25 [0x5a745a55e8627147e7105ca0539ec4a5f236172b7129949d8f7e84bc4a57667f515ed14eadc7bd5e172b71b75d99e9545a34f488d05047b18bd0b9d4422321271417b]
set_option maxHeartbeats 0 in
theorem s14l5_1:s14L5 s14d5_1:=s14g5 (s14h 35 30 [0x15eb44d28d11d0620ca7a8eb048c8c214a4e41]) (by decide+kernel)
def s14_d_5:=(s14d5_0++s14d5_1)
theorem s14_l_5:s14L5 s14_d_5:=(LA s14l5_0 s14l5_1)
def s14_x_5:=toC256 s14_d_5
abbrev s14L6:=LevelN true s14_T 6
theorem s14g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s14_T 5 22 0x3ffff 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s14_PM s14_QM s14_C16 s14_x_5 Wp hs=true):s14L6 Wp:=levelStep_fast (nx:=s14_x_5) hs s14_cfg s14_l_5 rfl h
def s14d6_0:=s14s 32 [0x93d45fb4ff43857e4de7da87e69f8647c5f15f2a9c10cec1f88077d445b503763f0c9fd095002ffb0eea0dca2d985b10d095063516bc1f79f9f69dbbe53e16b42d59fad4bb]
set_option maxHeartbeats 0 in
theorem s14l6_0:s14L6 s14d6_0:=s14g6 (s14h 198 25 [0xd122420194427d4532732d32a5228433e8ad6b595290584aa488c20d725608ae3413c69e6eba09861090128cbb0a0b8d95118429771b73a0b8d090e4c6d3c554dee2a8c8a0684a89ba88166953b17a6822b320d375192905c48534e8a19a54a0c165b4607b68cddca89a5]) (by decide+kernel)
def s14d6_1:=s14s 32 [0x67ef901aa81a521a080647cbf95a16ed150e845b915016df42fddf2802032fc214efa0f43550323e5f88a8b772a111a39505051bfbf7d087ea7fa83168d093d47b]
set_option maxHeartbeats 0 in
theorem s14l6_1:s14L6 s14d6_1:=s14g6 (s14h 222 42 [0xe76367e55a4197fb6836f83779530d74a179f517a8f8085c902198047e45e8021f008ddb9ba2f401178044e0601c76e201c49be8e01f77ffa207cde0e0981b2a1d61c043e010b9007bcff0041ee88081ccb7a0ecbf1806dc20c037e18035e793f00ffafc00fb9007bd7e01a70067c31f94187ec23fe57fa18065c018f005fccb,0x3e1d1c04ae601279a389a8f8e877c048eeda3ef2d30045e3b3c5bd030481bea182071f440]) (by decide+kernel)
def s14d6_2:=s14s 17 [0xd138a1a2afc306aa7da0b940a73f869c8d094865d9a183f73f5bb1d867c9f71f0f7a19fbf]
set_option maxHeartbeats 0 in
theorem s14l6_2:s14L6 s14d6_2:=s14g6 (s14h 142 70 [0xfe21c10c1b0051e0050e2bd4fed1da0843f8fa02572ca09efe8215f68dee54013b804de4d0ded0133b710027733428025f140127862c1ba02809bc02677407de5611d8c0025f218bd01238e504cf834186f72ad4762049af88f710775]) (by decide+kernel)
def s14_d_6:=(s14d6_0++(s14d6_1++s14d6_2))
theorem s14_l_6:s14L6 s14_d_6:=(LA s14l6_0 (LA s14l6_1 s14l6_2))
def s14_x_6:=toC256 s14_d_6
def s14_d_7:=s14s 19 [0x6a80c02a43e128680205402be3800ef078180000dc818d0b8216fc2debf]
set_option maxHeartbeats 0 in
theorem s14_l_7:LevelN true s14_T 7 s14_d_7:=levelStep_fast (nx:=s14_x_6) (s14h 370 25 [0x4cf1094cc4be697bc41f92135b8d8c0557b4bd2d777c6a56449c6d358202d2f222c582bc96d92134867116d883909929969a5a145312a2b40d092e3055531884e144020c05058ed084ec545c62ac610585172a4e2090c7413c1b2025311807710dd44863a208ae36c8f3a4437301129d02dd46e955a17a59388dd45cab1525c6,0x5e1c89894fb45315c29ae2179ca4b0c5312f34150bad56848a993e48ccdccfcc177a62866d6136dc4a711678517b699e2108a9e77717ac9d60a24b4d9752b2d36a69af05b94e7b8535c42eaab44f89c8834a044b09cca]) s14_cfg s14_l_6 rfl (by decide+kernel)
def s14_x_7:=toC256 s14_d_7
def s14_d_8:=s14s 1 [0xff]
theorem s14_l_8:LevelN true s14_T 8 s14_d_8:=levelStep_fast (nx:=s14_x_7) (s14h 16 25 [0x56b5ad2d685eb5ada67]) s14_cfg s14_l_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s14_L:LowN true s14_R s14_T 9:=lowSearch s14_B s14_l_8 (by decide+kernel)

def s15_T:Nat:=0xefa0efa0efa0efa
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s15_B s2_B s2_L (by decide+kernel)
def s15_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s15_s_0
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800]
def s15_QM:List Nat:=[1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def s15_C16:=toC16 s15_t.cuts
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 1 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s15_PM s15_QM s15_C16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s15s:=Packed.states g_in4 g_bank 11
def s15h:=Packed.hints s15_code
def s15_d_4:=s15s 1 [0x7f]
theorem s15_l_4:LevelN true s15_T 4 s15_d_4:=levelStep_fast (nx:=[]) (s15h 0 4 [0]) s15_cfg (LevelN_nil true s15_T 3) rfl (by decide+kernel)
theorem s15_L:LowN true s15_R s15_T 5:=lowSearch s15_B s15_l_4 (by decide+kernel)

def s16_T:Nat:=0xaf80af80af80af8
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s16_B s6_B s6_L (by decide+kernel)
def s16_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3],false)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s16_s_0
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[8,16,32,64,0x80,0x200,0x800]
def s16_QM:List Nat:=[1,2,4,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s16_C16:=toC16 s16_t.cuts
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 1 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s16_PM s16_QM s16_C16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s16s:=Packed.states g_in4 g_bank 11
def s16h:=Packed.hints s16_code
def s16_d_4:=s16s 1 [0x7f]
theorem s16_l_4:LevelN true s16_T 4 s16_d_4:=levelStep_fast (nx:=[]) (s16h 0 4 [0]) s16_cfg (LevelN_nil true s16_T 3) rfl (by decide+kernel)
theorem s16_L:LowN true s16_R s16_T 5:=lowSearch s16_B s16_l_4 (by decide+kernel)

def s17_T:Nat:=0x8f008f008f008f0
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s17_B s6_B s6_L (by decide+kernel)
def s17_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s17_s_0
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[4,5,6,7,11],[0,1,2,3,8,9,10,12,13,14,15])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[16,32,64,0x80,0x800]
def s17_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s17_C16:=toC16 s17_t.cuts
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 1 0x7ff 0x800 0x100200400801 0x7fffffffffffff s17_PM s17_QM s17_C16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s17s:=Packed.states g_in4 g_bank 11
def s17h:=Packed.hints s17_code
def s17_d_4:=s17s 1 [0x7f]
theorem s17_l_4:LevelN true s17_T 4 s17_d_4:=levelStep_fast (nx:=[]) (s17h 0 4 [0]) s17_cfg (LevelN_nil true s17_T 3) rfl (by decide+kernel)
theorem s17_L:LowN true s17_R s17_T 5:=lowSearch s17_B s17_l_4 (by decide+kernel)

def s18_T:Nat:=0xaea0aea0aea0aea
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
def s18_Z:List SliceD:=[]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=fun _ h=>by cases h
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide+kernel)
def s18_PM:List Nat:=[2,8,32,64,0x80,0x200,0x800]
def s18_QM:List Nat:=[1,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s18_C16:=toC16 s18_t.cuts
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 0 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s18_PM s18_QM s18_C16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s18s:=Packed.states g_in4 g_bank 11
def s18h:=Packed.hints s18_code
def s18_d_3:=s18s 1 [0x7f]
theorem s18_l_3:LevelN true s18_T 3 s18_d_3:=levelStep_fast (nx:=[]) (s18h 0 3 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl (by decide+kernel)
theorem s18_L:LowN true s18_R s18_T 4:=lowSearch s18_B s18_l_3 (by decide+kernel)

def s19_T:Nat:=0xa8efa000a8efa0
def s19_R:List Nat:=[0,1,2,3,4]
def s19_E:List (Nat×Nat×Nat):=[(0,4,5),(1,12,14),(2,1,5),(3,0,8),(4,3,19)]
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0x808080808080808,3,[3,4],false):=mkSlice (w:=3) s19_B s0_B s0_L (by decide+kernel)
theorem s19_s_1:SliceProp true s19_R s19_T (0xffff0000ffff,4,[3,0,2,1],false):=mkSlice (w:=0) s19_B s12_B s12_L (by decide+kernel)
theorem s19_s_2:SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false):=mkSlice (w:=4) s19_B s18_B s18_L (by decide+kernel)
theorem s19_s_3:SliceProp true s19_R s19_T (0xa0a0a0a0a0a0a0a,4,[1,3,4],false):=mkSlice (w:=1) s19_B s6_B s6_L (by decide+kernel)
theorem s19_s_4:SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false):=mkSlice (w:=0) s19_B s17_B s17_L (by decide+kernel)
theorem s19_s_5:SliceProp true s19_R s19_T (0xaaaaaaaaaaaaaaaa,5,[2,1,3,4],false):=mkSlice (w:=1) s19_B s15_B s15_L (by decide+kernel)
theorem s19_s_6:SliceProp true s19_R s19_T (0x3333333333333333,5,[0,2,3,4],false):=mkSlice (w:=0) s19_B s11_B s11_L (by decide+kernel)
theorem s19_s_7:SliceProp true s19_R s19_T (0x333300003333,3,[0,3,2],false):=mkSlice (w:=0) s19_B s10_B s10_L (by decide+kernel)
theorem s19_s_8:SliceProp true s19_R s19_T (0xcccccccccccccccc,5,[0,2,3,4],false):=mkSlice (w:=2) s19_B s16_B s16_L (by decide+kernel)
theorem s19_s_9:SliceProp true s19_R s19_T (0x8888888888888888,4,[2,3,4],false):=mkSlice (w:=3) s19_B s2_B s2_L (by decide+kernel)
theorem s19_s_10:SliceProp true s19_R s19_T (0xc0c0c0c0c0c0c0c0,3,[0,3,4],false):=mkSlice (w:=6) s19_B s9_B s9_L (by decide+kernel)
def s19_Z:List SliceD:=[(0x808080808080808,3,[3,4],false),(0xffff0000ffff,4,[3,0,2,1],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0xa0a0a0a0a0a0a0a,4,[1,3,4],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[2,1,3,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0x333300003333,3,[0,3,2],false),(0xcccccccccccccccc,5,[0,2,3,4],false),(0x8888888888888888,4,[2,3,4],false),(0xc0c0c0c0c0c0c0c0,3,[0,3,4],false)]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=by
 intro s hs;simp only [s19_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s19_s_0
 · exact s19_s_1
 · exact s19_s_2
 · exact s19_s_3
 · exact s19_s_4
 · exact s19_s_5
 · exact s19_s_6
 · exact s19_s_7
 · exact s19_s_8
 · exact s19_s_9
 · exact s19_s_10
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(6,[(2,2,3)]),(10,[])]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[5,7,8,9,10,11,13,14,15,19,21,23],[0,1,2,3,4,6,12,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[32,0x80,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x80000,0x200000,0x800000]
def s19_QM:List Nat:=[1,2,4,8,16,64,0x1000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s19_C16:=toC16 s19_t.cuts
set_option maxHeartbeats 0 in
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 12 0xfffff 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s19_PM s19_QM s19_C16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65540,6) else (65538,6)) else (65539,5)) else (bif bt v 4 then (13,5) else (10,5))) else (bif bt v 3 then (65542,4) else (9,4))) else (bif bt v 2 then (bif bt v 3 then (2,4) else (1,4)) else (65544,3))) else (bif bt v 1 then (bif bt v 2 then (65541,3) else (65537,3)) else (0,2)))
def s19s:=Packed.states g_in5 g_bank 11
def s19h:=Packed.hints s19_code
def s19_d_4:=s19s 6 [0x2e187cfec9e256818d250e8dc8959129f0d3473f973]
theorem s19_l_4:LevelN true s19_T 4 s19_d_4:=levelStep_fast (nx:=[]) (s19h 0 15 [0]) s19_cfg (LevelN_nil true s19_T 3) rfl (by decide+kernel)
def s19_x_4:=toC256 s19_d_4
abbrev s19L5:=LevelN true s19_T 5
theorem s19g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s19_T 4 12 0xfffff 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s19_PM s19_QM s19_C16 s19_x_4 Wp hs=true):s19L5 Wp:=levelStep_fast (nx:=s19_x_4) hs s19_cfg s19_l_4 rfl h
def s19d5_0:=s19s 32 [0xa912b4f9a183f707f617647e2564696193e6927abae7ebaa7aba63f12b40c44a9f5d10b9e3f5cd2254ec0095a7c6fc0b08fc4ad06f4de37244abd5cb0b923f12b41bd18d57ae385c53f68d1d6e7f27b18d1b97d]
set_option maxHeartbeats 0 in
theorem s19l5_0:s19L5 s19d5_0:=s19g5 (s19h 28 15 [0x30c2b860e3886b87030c80d74c32]) (by decide+kernel)
def s19d5_1:=s19s 13 [0x178c7e1aa2569f1bd0bc23f12b4faef90deaeeaed76c7e37a193e2567e14e6efe9febf]
set_option maxHeartbeats 0 in
theorem s19l5_1:s19L5 s19d5_1:=s19g5 (s19h 10 20 [0x6183b9dd1c]) (by decide+kernel)
def s19_d_5:=(s19d5_0++s19d5_1)
theorem s19_l_5:s19L5 s19_d_5:=(LA s19l5_0 s19l5_1)
def s19_x_5:=toC256 s19_d_5
def s19_d_6:=s19s 12 [0xd5025606f40601520d2c4a02011280006e40c6bf]
theorem s19_l_6:LevelN true s19_T 6 s19_d_6:=levelStep_fast (nx:=s19_x_5) (s19h 138 15 [0x71655d3820458bc42ee5acdd9eb4768769af0d23b0cb969e0d4f119cb466cf599cf350aec33bcec85f880fe12f14304a2aea154c10a954522c65195e0d0202f119c11f15c15219]) s19_cfg s19_l_5 rfl (by decide+kernel)
def s19_x_6:=toC256 s19_d_6
def s19_d_7:=s19s 1 [0xff]
theorem s19_l_7:LevelN true s19_T 7 s19_d_7:=levelStep_fast (nx:=s19_x_6) (s19h 9 15 [0x9249f0c9]) s19_cfg s19_l_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s19_L:LowN true s19_R s19_T 8:=lowSearch s19_B s19_l_7 (by decide+kernel)

def s20_T:Nat:=0xa8cc0000a8cc00
def s20_R:List Nat:=[0,1,2,3,4]
def s20_E:List (Nat×Nat×Nat):=[(0,18,19),(1,8,10),(2,17,21),(3,2,10),(4,3,19)]
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0xaaaaaaaaaaaaaaaa,6,[1,2,4,3],false):=mkSlice (w:=1) s20_B s8_B s8_L (by decide+kernel)
def s20_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,6,[1,2,4,3],false)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s20_s_0
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[10,11,14,15,19,21,23],[0,1,2,3,4,5,6,7,8,9,12,13,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[0x400,0x800,0x4000,0x8000,0x80000,0x200000,0x800000]
def s20_QM:List Nat:=[1,2,4,8,16,32,64,0x80,0x100,0x200,0x1000,0x2000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s20_C16:=toC16 s20_t.cuts
set_option maxHeartbeats 0 in
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 1 0x1ffffff 0x2000000 (ofL [0x4000002000001,0x10000008000,0x40000020]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0x7fffffffffffff]) s20_PM s20_QM s20_C16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s20s:=Packed.states g_in5 g_bank 11
def s20h:=Packed.hints s20_code
def s20_d_6:=s20s 1 [0xff]
theorem s20_l_6:LevelN true s20_T 6 s20_d_6:=levelStep_fast (nx:=[]) (s20h 0 4 [0]) s20_cfg (LevelN_nil true s20_T 5) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s20_L:LowN true s20_R s20_T 7:=lowSearch s20_B s20_l_6 (by decide+kernel)

def s21_T:Nat:=0x8888bafa8888bafa
def s21_R:List Nat:=[0,1,2,3,4]
def s21_E:List (Nat×Nat×Nat):=[(0,0,1),(1,12,14),(2,0,4),(3,6,14),(4,1,17)]
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0xf0f0f0f0f0f0f0f0,4,[4,3,1,0],true):=mkSlice (w:=4) s21_B s18_B s18_L (by decide+kernel)
theorem s21_s_1:SliceProp true s21_R s21_T (0xff00ff00ff00ff00,4,[0,1,2,4],false):=mkSlice (w:=8) s21_B s13_B s13_L (by decide+kernel)
def s21_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,4,[4,3,1,0],true),(0xff00ff00ff00ff00,4,[0,1,2,4],false)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s21_s_0
 · exact s21_s_1
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[1,3,4,5,6,7,9,11,12,13,15,19,23,27,31],[0,2,8,10,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x800,0x1000,0x2000,0x8000,0x80000,0x800000,0x8000000,0x80000000]
def s21_QM:List Nat:=[1,4,0x100,0x400,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s21_C16:=toC16 s21_t.cuts
set_option maxHeartbeats 0 in
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 2 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s21_PM s21_QM s21_C16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65544,2) else (65537,2)) else (0,1))
def s21s:=Packed.states g_in5 g_bank 11
def s21h:=Packed.hints s21_code
def s21_d_3:=s21s 2 [0x2f287880a7]
theorem s21_l_3:LevelN true s21_T 3 s21_d_3:=levelStep_fast (nx:=[]) (s21h 0 5 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl (by decide+kernel)
def s21_x_3:=toC256 s21_d_3
def s21_d_4:=s21s 5 [0x2565ebd66f002f497af3b7]
theorem s21_l_4:LevelN true s21_T 4 s21_d_4:=levelStep_fast (nx:=s21_x_3) (s21h 1 5 [3]) s21_cfg s21_l_3 rfl (by decide+kernel)
def s21_x_4:=toC256 s21_d_4
def s21_d_5:=s21s 1 [0xff]
theorem s21_l_5:LevelN true s21_T 5 s21_d_5:=levelStep_fast (nx:=s21_x_4) (s21h 7 5 [0x259]) s21_cfg s21_l_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s21_L:LowN true s21_R s21_T 6:=lowSearch s21_B s21_l_5 (by decide+kernel)

def s22_T:Nat:=0xeaaac0aaeaaac0aa
def s22_R:List Nat:=[0,1,2,3,4]
def s22_E:List (Nat×Nat×Nat):=[(0,0,1),(1,12,14),(2,10,14),(3,1,9),(4,9,25)]
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0xcccccccccccccccc,4,[0,2,3,4],false):=mkSlice (w:=2) s22_B s12_B s12_L (by decide+kernel)
def s22_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3,4],false)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s22_s_0
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[1,3,5,7,14,15,17,19,21,23,25,27,29,30,31],[0,2,4,6,8,9,10,11,12,13,16,18,20,22,24,26,28])
set_option maxHeartbeats 0 in
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[2,8,32,0x80,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s22_QM:List Nat:=[1,4,16,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x10000000]
def s22_C16:=toC16 s22_t.cuts
set_option maxHeartbeats 0 in
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 1 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s22_PM s22_QM s22_C16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s22s:=Packed.states g_in5 g_bank 11
def s22h:=Packed.hints s22_code
def s22_d_4:=s22s 1 [0xff]
theorem s22_l_4:LevelN true s22_T 4 s22_d_4:=levelStep_fast (nx:=[]) (s22h 0 4 [0]) s22_cfg (LevelN_nil true s22_T 3) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s22_L:LowN true s22_R s22_T 5:=lowSearch s22_B s22_l_4 (by decide+kernel)

def s23_T:Nat:=0x2cec2cec2cec2cec
def s23_R:List Nat:=[0,1,2,3]
def s23_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s23_B s6_B s6_L (by decide+kernel)
def s23_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s23_s_0
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[4,8,32,64,0x80,0x400,0x800,0x2000]
def s23_QM:List Nat:=[1,2,16,0x100,0x200,0x1000,0x4000,0x8000]
def s23_C16:=toC16 s23_t.cuts
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 1 0xff 0x100 0x101010101010101 0xffffffffffffffff s23_PM s23_QM s23_C16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s23s:=Packed.states g_in4 g_bank 11
def s23h:=Packed.hints s23_code
def s23_d_4:=s23s 1 [0x7f]
theorem s23_l_4:LevelN true s23_T 4 s23_d_4:=levelStep_fast (nx:=[]) (s23h 0 4 [0]) s23_cfg (LevelN_nil true s23_T 3) rfl (by decide+kernel)
theorem s23_L:LowN true s23_R s23_T 5:=lowSearch s23_B s23_l_4 (by decide+kernel)

def s24_T:Nat:=0xac00ac00ac00ac0
def s24_R:List Nat:=[0,1,2,3]
def s24_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s24_B s6_B s6_L (by decide+kernel)
def s24_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s24_s_0
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[6,7,9,11],[0,1,2,3,4,5,8,10,12,13,14,15])
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[64,0x80,0x200,0x800]
def s24_QM:List Nat:=[1,2,4,8,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s24_C16:=toC16 s24_t.cuts
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 1 0xfff 0x1000 0x1001001001 0xffffffffffff s24_PM s24_QM s24_C16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s24s:=Packed.states g_in4 g_bank 11
def s24h:=Packed.hints s24_code
def s24_d_4:=s24s 1 [0x7f]
theorem s24_l_4:LevelN true s24_T 4 s24_d_4:=levelStep_fast (nx:=[]) (s24h 0 4 [0]) s24_cfg (LevelN_nil true s24_T 3) rfl (by decide+kernel)
theorem s24_L:LowN true s24_R s24_T 5:=lowSearch s24_B s24_l_4 (by decide+kernel)

def s25_T:Nat:=0x88f088f088f088f0
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
theorem s25_s_0:SliceProp true s25_R s25_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s25_B s10_B s10_L (by decide+kernel)
def s25_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=by
 intro s hs;simp only [s25_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s25_s_0
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide+kernel)) (by decide+kernel)
def s25_PM:List Nat:=[16,32,64,0x80,0x800,0x8000]
def s25_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s25_C16:=toC16 s25_t.cuts
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 1 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s25_PM s25_QM s25_C16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s25s:=Packed.states g_in4 g_bank 11
def s25h:=Packed.hints s25_code
def s25_d_3:=s25s 1 [0x7f]
theorem s25_l_3:LevelN true s25_T 3 s25_d_3:=levelStep_fast (nx:=[]) (s25h 0 4 [0]) s25_cfg (LevelN_nil true s25_T 2) rfl (by decide+kernel)
theorem s25_L:LowN true s25_R s25_T 4:=lowSearch s25_B s25_l_3 (by decide+kernel)

def stop_T:Nat:=0xefcccfa8a00000
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,20,21),(1,25,27),(2,17,21),(3,19,27),(4,5,21),(5,0,32)]
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
theorem stop_s_0:SliceProp true stop_R stop_T (0x8000800080008000,3,[4,5],false):=mkSlice (w:=15) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_1:SliceProp true stop_R stop_T (0x808000008080000,3,[3,5],false):=mkSlice (w:=19) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_2:SliceProp true stop_R stop_T (0x8888000088880000,4,[2,3,5],false):=mkSlice (w:=19) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_3:SliceProp true stop_R stop_T (0xc0c00000c0c0000,4,[0,5,3],false):=mkSlice (w:=18) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_4:SliceProp true stop_R stop_T (0x3333000033330000,5,[0,2,5,3],false):=mkSlice (w:=16) stop_B s11_B s11_L (by decide+kernel)
theorem stop_s_5:SliceProp true stop_R stop_T (0xc000c000c000c00,4,[0,5,4],false):=mkSlice (w:=10) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_6:SliceProp true stop_R stop_T (0x33000000330000,3,[0,5,2],false):=mkSlice (w:=16) stop_B s10_B s10_L (by decide+kernel)
theorem stop_s_7:SliceProp true stop_R stop_T (0xaa00aa00aa00aa00,6,[1,2,4,5],false):=mkSlice (w:=9) stop_B s8_B s8_L (by decide+kernel)
theorem stop_s_8:SliceProp true stop_R stop_T (0xf000f000f000f000,5,[0,1,5,4],false):=mkSlice (w:=12) stop_B s24_B s24_L (by decide+kernel)
theorem stop_s_9:SliceProp true stop_R stop_T (0xff000000ff0000,4,[5,0,2,1],false):=mkSlice (w:=16) stop_B s12_B s12_L (by decide+kernel)
theorem stop_s_10:SliceProp true stop_R stop_T (0xffffffff00000000,6,[3,4,2,0,1],true):=mkSlice (w:=32) stop_B s21_B s21_L (by decide+kernel)
theorem stop_s_11:SliceProp true stop_R stop_T (0x800080008000800,3,[4,5],false):=mkSlice (w:=11) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_12:SliceProp true stop_R stop_T (0xa0a00000a0a0000,4,[1,5,3],false):=mkSlice (w:=17) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_13:SliceProp true stop_R stop_T (0x8888888888888888,6,[2,5,4,3],false):=mkSlice (w:=3) stop_B s4_B s4_L (by decide+kernel)
theorem stop_s_14:SliceProp true stop_R stop_T (0xf0f0f0f000000000,4,[1,0,4,3],false):=mkSlice (w:=36) stop_B s18_B s18_L (by decide+kernel)
theorem stop_s_15:SliceProp true stop_R stop_T (0xa000a000a000a000,4,[1,4,5],false):=mkSlice (w:=13) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_16:SliceProp true stop_R stop_T (0x2222222222222222,5,[4,2,5,3],false):=mkSlice (w:=1) stop_B s11_B s11_L (by decide+kernel)
theorem stop_s_17:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a,6,[1,5,4,3],false):=mkSlice (w:=1) stop_B s7_B s7_L (by decide+kernel)
theorem stop_s_18:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a0,5,[1,4,5,3],false):=mkSlice (w:=5) stop_B s23_B s23_L (by decide+kernel)
theorem stop_s_19:SliceProp true stop_R stop_T (0xa000a000a000a00,4,[1,4,5],false):=mkSlice (w:=9) stop_B s5_B s5_L (by decide+kernel)
theorem stop_s_20:SliceProp true stop_R stop_T (0xff00ff00ff00ff,5,[5,0,4,2,1],false):=mkSlice (w:=0) stop_B s22_B s22_L (by decide+kernel)
theorem stop_s_21:SliceProp true stop_R stop_T (0x33003300330033,4,[0,4,5,2],false):=mkSlice (w:=0) stop_B s25_B s25_L (by decide+kernel)
theorem stop_s_22:SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c0,5,[0,5,4,3],false):=mkSlice (w:=6) stop_B s23_B s23_L (by decide+kernel)
theorem stop_s_23:SliceProp true stop_R stop_T (0x22002200220022,3,[4,5,2],false):=mkSlice (w:=1) stop_B s10_B s10_L (by decide+kernel)
theorem stop_s_24:SliceProp true stop_R stop_T (0xaa00aa00aa00aa,4,[5,4,2,1],false):=mkSlice (w:=1) stop_B s12_B s12_L (by decide+kernel)
theorem stop_s_25:SliceProp true stop_R stop_T (0xf0f00000f0f00000,4,[0,1,5,3],false):=mkSlice (w:=20) stop_B s18_B s18_L (by decide+kernel)
theorem stop_s_26:SliceProp true stop_R stop_T (0xc0c00000c0c00000,3,[0,5,3],false):=mkSlice (w:=22) stop_B s9_B s9_L (by decide+kernel)
theorem stop_s_27:SliceProp true stop_R stop_T (0xffff0000ffff0000,8,[0,1,2,5,3],false):=mkSlice (w:=16) stop_B s19_B s19_L (by decide+kernel)
theorem stop_s_28:SliceProp true stop_R stop_T (0x2222000022220000,3,[2,5,3],false):=mkSlice (w:=17) stop_B s9_B s9_L (by decide+kernel)
theorem stop_s_29:SliceProp true stop_R stop_T (0xa0a0a0a000000000,3,[1,4,3],false):=mkSlice (w:=37) stop_B s9_B s9_L (by decide+kernel)
theorem stop_s_30:SliceProp true stop_R stop_T (0x808080808080808,4,[5,3,4],false):=mkSlice (w:=3) stop_B s1_B s1_L (by decide+kernel)
theorem stop_s_31:SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,9,[1,2,4,5,3],false):=mkSlice (w:=1) stop_B s14_B s14_L (by decide+kernel)
theorem stop_s_32:SliceProp true stop_R stop_T (0xff00ff00ff00ff00,7,[0,1,2,5,4],false):=mkSlice (w:=8) stop_B s20_B s20_L (by decide+kernel)
def stop_Z:List SliceD:=[(0x8000800080008000,3,[4,5],false),(0x808000008080000,3,[3,5],false),(0x8888000088880000,4,[2,3,5],false),(0xc0c00000c0c0000,4,[0,5,3],false),(0x3333000033330000,5,[0,2,5,3],false),(0xc000c000c000c00,4,[0,5,4],false),(0x33000000330000,3,[0,5,2],false),(0xaa00aa00aa00aa00,6,[1,2,4,5],false),(0xf000f000f000f000,5,[0,1,5,4],false),(0xff000000ff0000,4,[5,0,2,1],false),(0xffffffff00000000,6,[3,4,2,0,1],true),(0x800080008000800,3,[4,5],false),(0xa0a00000a0a0000,4,[1,5,3],false),(0x8888888888888888,6,[2,5,4,3],false),(0xf0f0f0f000000000,4,[1,0,4,3],false),(0xa000a000a000a000,4,[1,4,5],false),(0x2222222222222222,5,[4,2,5,3],false),(0xa0a0a0a0a0a0a0a,6,[1,5,4,3],false),(0xa0a0a0a0a0a0a0a0,5,[1,4,5,3],false),(0xa000a000a000a00,4,[1,4,5],false),(0xff00ff00ff00ff,5,[5,0,4,2,1],false),(0x33003300330033,4,[0,4,5,2],false),(0xc0c0c0c0c0c0c0c0,5,[0,5,4,3],false),(0x22002200220022,3,[4,5,2],false),(0xaa00aa00aa00aa,4,[5,4,2,1],false),(0xf0f00000f0f00000,4,[0,1,5,3],false),(0xc0c00000c0c00000,3,[0,5,3],false),(0xffff0000ffff0000,8,[0,1,2,5,3],false),(0x2222000022220000,3,[2,5,3],false),(0xa0a0a0a000000000,3,[1,4,3],false),(0x808080808080808,4,[5,3,4],false),(0xaaaaaaaaaaaaaaaa,9,[1,2,4,5,3],false),(0xff00ff00ff00ff00,7,[0,1,2,5,4],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(7,[(0,2,3)]),(21,[]),(22,[]),(23,[]),(24,[]),(10,[(0,1,3)]),(7,[(2,2,3)]),(25,[]),(26,[]),(27,[(0,3,4)]),(28,[]),(29,[]),(27,[]),(27,[(2,3,4)]),(27,[(3,2,3)]),(27,[(3,3,4)]),(7,[(3,2,3)]),(30,[]),(27,[(0,3,4),(1,5,2)]),(27,[(0,3,4),(3,5,0)]),(27,[(1,3,4)]),(27,[(1,2,4)]),(27,[(3,2,4)]),(27,[(1,2,3)]),(27,[(3,2,3),(3,5,0)]),(31,[(0,2,3),(0,5,4)]),(16,[(2,2,3)]),(4,[(0,0,1)]),(10,[(3,0,3)]),(4,[(2,2,3)]),(31,[(0,3,4),(1,5,1)]),(10,[(3,0,2)]),(27,[(1,2,4),(0,5,3)]),(27,[(0,3,4),(1,2,4)]),(10,[(2,3,4)]),(7,[(0,2,3),(3,4,0)]),(10,[(2,2,4)]),(7,[(1,2,3)]),(31,[(0,2,3),(2,2,3)]),(31,[(0,2,4),(3,5,3)]),(31,[(3,3,4),(3,5,2)]),(31,[(0,3,4),(3,5,2)]),(31,[(0,3,4)]),(31,[(0,2,3),(3,5,4)]),(31,[(2,2,3),(3,5,4)]),(31,[(0,2,4),(1,5,3)]),(31,[(0,2,3)]),(31,[(2,2,3)]),(31,[(1,1,3),(0,5,2)]),(31,[(0,3,4),(3,5,1)]),(31,[(0,2,4)]),(31,[(0,2,3),(1,5,1)]),(27,[(1,2,4),(0,5,0)]),(31,[(3,1,3),(3,5,2)]),(31,[(0,0,4),(1,5,1),(0,4,3)]),(31,[(0,0,3),(3,5,4)]),(31,[(0,2,3),(0,5,0)]),(31,[(3,1,3)]),(31,[(0,0,3)]),(31,[(2,0,3),(3,5,4)]),(31,[(0,0,4),(1,5,1)]),(31,[(0,0,3),(1,5,1)]),(27,[(3,2,4),(3,5,3)]),(31,[(0,0,2)]),(31,[(0,3,4),(0,2,4)]),(31,[(0,4,2),(0,4,3),(1,1,6)]),(31,[(0,2,3),(2,5,1)]),(31,[(2,0,3),(3,5,2)]),(31,[(0,3,4),(0,0,4)]),(31,[(0,0,4)]),(31,[(3,3,4)]),(31,[(1,1,3)]),(31,[(2,0,1)]),(31,[(3,1,4)]),(31,[(0,2,3),(0,4,5),(3,6,3)]),(31,[]),(27,[(2,3,4),(3,2,4)]),(27,[(2,3,4),(3,3,4)]),(31,[(0,3,4),(3,3,4)]),(31,[(2,2,3),(0,5,4)]),(31,[(2,0,3)]),(31,[(0,2,3),(3,5,0)]),(31,[(3,1,2)]),(31,[(3,1,4),(0,2,4)]),(27,[(1,2,4),(2,5,3)]),(31,[(0,0,3),(3,5,2)]),(31,[(0,3,4),(3,1,4)]),(27,[(0,3,4),(1,3,4)]),(31,[(2,2,3),(3,5,0)]),(27,[(1,3,4),(2,3,4)]),(27,[(2,0,3)]),(31,[(0,2,3),(0,4,5),(2,0,6)]),(7,[(2,2,3),(3,2,3)]),(16,[(0,0,1)]),(10,[(0,1,3),(3,5,2)]),(27,[(0,0,3),(1,5,2)]),(31,[(0,3,4),(2,2,3)]),(27,[(1,2,4),(0,0,5),(0,4,3)]),(27,[(0,0,3)]),(31,[(0,0,3),(2,2,3)]),(27,[(0,0,4),(3,5,3)]),(31,[(0,2,3),(0,4,5),(1,1,6)]),(27,[(0,0,4)]),(31,[(3,1,3),(0,2,3)]),(31,[(0,0,3),(0,2,3)]),(31,[(0,3,4),(0,2,3)]),(27,[(0,0,4),(1,5,3)]),(27,[(0,4,3),(1,4,3),(3,5,6)]),(10,[(0,1,3),(1,5,4)]),(27,[(2,0,4),(1,5,3)]),(27,[(1,2,4),(2,3,4)]),(31,[(0,3,4),(1,5,2)]),(27,[(2,0,4),(3,5,3)]),(31,[(1,1,3),(0,2,3)]),(31,[(0,0,4),(0,2,3)]),(27,[(2,3,4),(2,0,3)]),(27,[(2,0,4)]),(31,[(3,1,4),(0,2,3)]),(31,[(0,2,3),(3,3,4)]),(27,[(3,2,3),(1,5,4)]),(31,[(0,2,3),(2,0,3)]),(31,[(0,4,3),(3,5,2),(0,2,3)]),(31,[(0,0,4),(2,2,3)]),(31,[(0,4,3),(1,1,5),(3,5,2)]),(27,[(3,2,4),(1,5,3)]),(31,[(0,2,3),(3,1,5),(3,6,0)]),(27,[(0,0,3),(3,5,1)]),(31,[(0,0,4),(1,5,1),(0,2,3)]),(31,[(0,4,3),(1,1,5),(0,2,3)]),(31,[(0,4,3),(2,1,5),(3,5,2)]),(31,[(0,2,4),(2,2,3)]),(27,[(0,0,3),(3,5,1),(1,5,2)]),(31,[(0,0,3),(1,5,1),(0,2,3)]),(31,[(3,1,4),(0,4,2),(3,6,3)]),(31,[(0,2,3),(0,0,5),(1,6,1)]),(31,[(0,0,3),(3,5,4),(3,6,2)]),(27,[(0,0,3),(2,3,4)]),(31,[(3,1,3),(3,5,2),(0,2,3)]),(27,[(0,3,4),(2,0,4)]),(31,[(2,2,3),(0,4,2),(3,6,3)]),(31,[(2,0,3),(3,5,4),(3,6,2)]),(27,[(3,3,4),(3,5,0)]),(27,[(2,3,4),(0,0,4)]),(31,[(0,2,3),(3,5,0),(1,5,1)]),(31,[(0,2,3),(1,5,0)]),(31,[(0,4,3),(1,2,5),(1,1,5)]),(27,[(1,2,3),(2,5,4)]),(27,[(2,0,4),(2,0,3)]),(31,[(0,2,3),(3,5,1)]),(31,[(0,4,3),(3,5,4),(3,6,2)]),(27,[(0,0,3),(1,5,4)]),(27,[(2,0,3),(0,0,3)]),(27,[(1,3,4),(0,5,0)]),(31,[(0,2,4),(0,2,3)]),(27,[(2,3,4),(3,5,0)]),(27,[(0,0,3),(2,5,4)]),(32,[(1,3,4),(0,5,1)]),(31,[(2,4,3),(3,5,2),(1,6,0)]),(31,[(0,2,3),(1,5,0),(1,5,1)]),(31,[(0,0,4),(1,5,1),(0,2,3),(2,6,7)]),(31,[(0,2,3),(3,5,0),(3,5,1)]),(27,[(0,0,3),(1,3,4)]),(31,[(0,0,3),(3,5,2),(0,2,3)]),(27,[(1,3,4),(2,0,3)]),(27,[(2,3,4),(2,0,4)]),(27,[(2,0,3),(2,5,4)]),(31,[(1,1,3),(0,2,5),(3,6,0)])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[21,23,27,29,31,32,33,34,35,38,39,42,43,46,47,48,49,50,51,53,54,55],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,22,24,25,26,28,30,36,37,40,41,44,45,52,56,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[0x200000,0x800000,0x8000000,0x20000000,0x80000000,0x100000000,0x200000000,0x400000000,0x800000000,0x4000000000,0x8000000000,0x40000000000,0x80000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x20000000000000,0x40000000000000,0x80000000000000]
def stop_QM:List Nat:=[1,2,4,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000,0x1000000000,0x2000000000,0x10000000000,0x20000000000,0x100000000000,0x200000000000,0x10000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16:=toC16 stop_t.cuts
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 188 0x3ffffffffff 0x40000000000 (ofL [0x40000000001,0x1000000,0x1000000000040,0x40000000,0x40000000001000,0x1000000000,0x40000,0x40000000001,0x1000000,0x1000000000040,0x40000000,0x40000000001000,0x1000000000,0x40000,0x40000000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffff]) stop_PM stop_QM stop_C16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (1182,12) else (950,12)) else (bif bt v 11 then (949,12) else (791,12))) else (bif bt v 10 then (bif bt v 11 then (86,12) else (64,12)) else (116,11))) else (bif bt v 9 then (bif bt v 10 then (101,11) else (100,11)) else (bif bt v 10 then (75,11) else (71,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (61,11) else (60,11)) else (bif bt v 10 then (58,11) else (57,11))) else (bif bt v 9 then (bif bt v 10 then (56,11) else (55,11)) else (bif bt v 10 then (47,11) else (45,11))))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (26,11) else (18,11)) else (59,10)) else (bif bt v 9 then (53,10) else (52,10))) else (bif bt v 8 then (bif bt v 9 then (51,10) else (50,10)) else (bif bt v 9 then (49,10) else (48,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (46,10) else (44,10)) else (bif bt v 9 then (43,10) else (39,10))) else (bif bt v 8 then (bif bt v 9 then (38,10) else (32,10)) else (bif bt v 9 then (11,10) else (3,10)))) else (bif bt v 7 then (bif bt v 8 then (42,9) else (37,9)) else (bif bt v 8 then (36,9) else (35,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (34,9) else (33,9)) else (bif bt v 8 then (20,9) else (5,9))) else (bif bt v 7 then (40,8) else (31,8))) else (bif bt v 6 then (bif bt v 7 then (30,8) else (29,8)) else (bif bt v 7 then (28,8) else (27,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (19,8) else (16,8)) else (bif bt v 7 then (14,8) else (6,8))) else (bif bt v 6 then (65540,7) else (65538,7))) else (bif bt v 5 then (bif bt v 6 then (25,7) else (24,7)) else (bif bt v 6 then (23,7) else (22,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (17,7) else (13,7)) else (65539,6)) else (bif bt v 5 then (12,6) else (10,6))) else (bif bt v 4 then (bif bt v 5 then (9,6) else (8,6)) else (65544,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65542,5) else (65541,5)) else (bif bt v 4 then (7,5) else (2,5))) else (bif bt v 3 then (65543,4) else (65537,4)))) else (bif bt v 1 then (bif bt v 2 then (65536,3) else (1,3)) else (0,2)))
def stops:=Packed.states g_in6 g_bank 11
def stoph:=Packed.hints stop_code
def stop_d_3:=stops 5 [0x1eb78244f806bb43c7c035e0913e000ffd1822034c5164e]
theorem stop_l_3:LevelN true stop_T 3 stop_d_3:=levelStep_fast (nx:=[]) (stoph 0 191 [0]) stop_cfg (LevelN_nil true stop_T 2) rfl (by decide+kernel)
def stop_x_3:=toC256 stop_d_3
abbrev stopL4:=LevelN true stop_T 4
theorem stopg4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 3 188 0x3ffffffffff 0x40000000000 (ofL [0x40000000001,0x1000000,0x1000000000040,0x40000000,0x40000000001000,0x1000000000,0x40000,0x40000000001,0x1000000,0x1000000000040,0x40000000,0x40000000001000,0x1000000000,0x40000,0x40000000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffff]) stop_PM stop_QM stop_C16 stop_x_3 Wp hs=true):stopL4 Wp:=levelStep_fast (nx:=stop_x_3) hs stop_cfg stop_l_3 rfl h
def stopd4_0:=stops 32 [0x539a486ca5914c20a8b396101861f60de0914712400a9cf9157b48e9a78a60d64aa21e214228fc0b8193288640546480c4b22142c543045163e064932f47d411f3008067c28881458fa0a54bb14401545d419908b88207e0a7fe4b229a104001f504530c880c1a6593882546299142ec7c540400d34fc9]
set_option maxHeartbeats 0 in
theorem stopl4_0:stopL4 stopd4_0:=stopg4 (stoph 9 191 [0x341168345a20d1]) (by decide+kernel)
def stopd4_1:=stops 32 [0x219203e248a1a468a708049ba0958a84157b229a9b0d443003e490d749a0993249220d0f88a2a2176d2502d2c8818a6450d90976089c1003e491c14aa0bf0e19f08a2035c01f905a5048f0e0b14423888260f0fc210ab1040fc150252c956b0aad31440a1193e8143187415c00244f944c154a714070ccd]
set_option maxHeartbeats 0 in
theorem stopl4_1:stopL4 stopd4_1:=stopg4 (stoph 2 193 [0x363]) (by decide+kernel)
def stopd4_2:=stops 32 [0x6bf43c7cc223a31e8651c70260f031d384245ac2b72c5101eb7a727104a182a93e14440cbc7cc10f568779a88668639aa5cd99443786c281e41224568e281aa09964c924526240072cf9172324592439200f91471c715164508db034422647e411435122b5007c04150231441598a3f20f21434a2880010ec93c1]
set_option maxHeartbeats 0 in
theorem stopl4_2:stopL4 stopd4_2:=stopg4 (stoph 7 193 [0x40c3c018780c3c0d1]) (by decide+kernel)
def stopd4_3:=stops 11 [0x3536430858ce826a219f1f10c25de12bb41547160e8fe4134593c572d45045a22a86b9e4c32823a38fc5]
set_option maxHeartbeats 0 in
theorem stopl4_3:stopL4 stopd4_3:=stopg4 (stoph 2 194 [0xd1]) (by decide+kernel)
def stop_d_4:=((stopd4_0++stopd4_1)++(stopd4_2++stopd4_3))
theorem stop_l_4:stopL4 stop_d_4:=(LA (LA stopl4_0 stopl4_1) (LA stopl4_2 stopl4_3))
def stop_x_4:=toC256 stop_d_4
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 188 0x3ffffffffff 0x40000000000 (ofL [0x40000000001,0x1000000,0x1000000000040,0x40000000,0x40000000001000,0x1000000000,0x40000,0x40000000001,0x1000000,0x1000000000040,0x40000000,0x40000000001000,0x1000000000,0x40000,0x40000000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffff]) stop_PM stop_QM stop_C16 stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nx:=stop_x_4) hs stop_cfg stop_l_4 rfl h
def stopd5_0:=stops 32 [0xbee8bea97410f8b4d5f34ba15a3e2c0634d659146aec757c52e88f8a63abde97447e832c845139a0db2a8f8c86036c47d8b217619d247d7b3011818d55841965927311f507e2882ece9223e15ac34d45908ea20bb370b011f007c71a0b67b0a63a3e297582f1ec82e58fd9]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 15 191 [0x2a156c06b7e0b7e0d10]) (by decide+kernel)
def stopd5_1:=stops 32 [0x1680359408f20833a48a61065908ea209b84406007d4108c0cd6443710e30d32c7c590c83ec9aa10759648cd86b629874205446229934231d0c6b2c9a582c2bf14a550539d2436402ac8a53a19f38b1f2c871858a2e8422f2c7c1d2bd14c9a11aa862a36450d7ec00fd9]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 25 193 [0xb4da4d1168b4602d041a24df7836b10cc1bf]) (by decide+kernel)
def stopd5_2:=stops 32 [0x600b5473f221d75067029a104001f914530e880c58fd14a953a88686d87c9a1c7912ea10ec40e7851a3a8b984d87c1d32d0063a810f410670d200182ca099042cf80074c75011e820ce1a4127445c2083f154014eba94d412d288b880c7e452c569a5862940d300e8fd9]
set_option maxHeartbeats 0 in
theorem stopl5_2:stopL5 stopd5_2:=stopg5 (stoph 25 199 [0x369341acd46bb41b0d121a0d133c9a4d01a2d2688c]) (by decide+kernel)
def stopd5_3:=stops 32 [0x1f36c517714e1abf6c9b085dda3432fcb26871a85d43dd87421b0b011aaaa4826dd1509c3326d21cf007c5514598744343326d20a3655173081367c0531da43f2caa6bec74b1c5326b2659d419c0a684100dd3f228442560d754298ed21f762a92d8e8a846199376326590839e00fd5]
set_option maxHeartbeats 0 in
theorem stopl5_3:stopL5 stopd5_3:=stopg5 (stoph 5 191 [0x7ff3c33]) (by decide+kernel)
def stopd5_4:=stops 32 [0x29c8419a3474586cec74b253545390833628fd8a6550d7f4d3580c9741326a49200d8a41a6920b3f47c6560104a1000b34d950236a14a86b2bfe0101c68117420a3fa3e4d00bfa8f259881814a28ac1d0446a00f9921181c64ea58f80bba01b2c8461b1ad51f30c00fc5]
set_option maxHeartbeats 0 in
theorem stopl5_4:stopL5 stopd5_4:=stopg5 (stoph 17 204 [0x19999506fbf3133f7e60d01]) (by decide+kernel)
def stopd5_5:=stops 32 [0x10c5b8a17b2c91bb6486703dc285d450b40359c84f219ac01eee0285a2cf6b028c47e51b4cb20833a48a6106595429c64b359643078ba49b4a8304b2d6c806054200f90c10f7751c4bc40215ad5c01628eaa8530e865aa143899c43359c018258ff1]
set_option maxHeartbeats 0 in
theorem stopl5_5:stopL5 stopd5_5:=stopg5 (stoph 9 206 [0x80b5bf168345a3]) (by decide+kernel)
def stopd5_6:=stops 32 [0x3696165ad5005a2bc4285023ada6550419d1453083036d9546287510956aa6da9e20150a3f151fd4ea59ac4336550c1e2e8a596b540168af1c0811d42058186cb218e3a48a652614659101801fa4b4c484050f900a851f8c8fea7936b0188fd9]
set_option maxHeartbeats 0 in
theorem stopl5_6:stopL5 stopd5_6:=stopg5 (stoph 6 208 [0x4068c]) (by decide+kernel)
def stopd5_7:=stops 32 [0xa61019162c8438e32102cb218e3648ea8a52c920c00fa8a3a6c4355428f87583d1765382150a3f068634f64d54472a740306a750caeb059ea3fac128f2102c7d3550a70d36b0f162691baa147e1ac0e9b43dcb45566d32a820ce8a2984195550a7152cd5550c003c42853c5]
set_option maxHeartbeats 0 in
theorem stopl5_7:stopL5 stopd5_7:=stopg5 (stoph 18 211 [0x3de233106882d56880d36a341]) (by decide+kernel)
def stopd5_8:=stops 32 [0x22d523b0cc8ac26ab218b36291da838d0ed95584585a6c3a14bc992a10e3468a3840a5349005950a50880f83a872c43764d0a52418fc8a08a9d814714d34b4c6e8074d55013a820ce8a29840655200e9aaa02750419d1453080c9a6a8074d65023c820c006453c9]
set_option maxHeartbeats 0 in
theorem stopl5_8:stopL5 stopd5_8:=stopg5 (stoph 11 201 [0x681af8cc0d7d5f78fbc]) (by decide+kernel)
def stopd5_9:=stops 32 [0x10575e069ccb211aa825ca203322846066b22065e3e388bc8a4a6f200e2a3a6c3a48034a844091d0c112e8a1c65aa483003ea2a1e9648528b4d8eb22cd65855176538205163f069528664d0e3cccaa4725987438d8003e15431c68d0891458f83a5002cd10d68ed]
set_option maxHeartbeats 0 in
theorem stopl5_9:stopL5 stopd5_9:=stopg5 (stoph 28 202 [0x6decfc0dec80ddd9f806d600dbc06de037301b78036701b59b00d9d9f806ce0363006b6aea3]) (by decide+kernel)
def stopd5_10:=stops 32 [0x292cca29c20cc53139d8218465d14b553544025c01388a11aa823ca61a0eb9f1c465d96693945204788946a88630ec110b861f3440048a4606343e7174976e046ab684b55d4070fa08334d148415da4848104b4f955d25abcaea1f87d041966de14dd]
set_option maxHeartbeats 0 in
theorem stopl5_10:stopL5 stopd5_10:=stopg5 (stoph 26 220 [0x72e038f0340e4c2d2681c7abaeb80716368070e038b01c391a0706037f01bfbde01bd873f]) (by decide+kernel)
def stopd5_11:=stops 32 [0x809744021313ea2dc5aa0282d912f19b45d16314d3512d11250ab402bac2e3ea23a155a5d04482d3511517414e7490d930cb2298ece1196b2886974324531d4414ba19247ec660f36aa5ae010b9022e8cc879b5522d4bb48325830236c08197608f5954a0230013c5]
set_option maxHeartbeats 0 in
theorem stopl5_11:stopL5 stopd5_11:=stopg5 (stoph 13 230 [0x16fb937dfef868365a6d12b]) (by decide+kernel)
def stopd5_12:=stops 32 [0x8d541345328475104c0f1f585d30edc6950941c66d0063a808f410670d20f18ea28a5da0d66932aa469508e320a0394b07800f9c4220642774ba11e0cd9f000e98ea00bd0ab0418fc3513d2e8559061d2d965508e2a096942ac4063f4544d00dd]
set_option maxHeartbeats 0 in
theorem stopl5_12:stopL5 stopd5_12:=stopg5 (stoph 11 231 [0xc1a2d0068b46571]) (by decide+kernel)
def stopd5_13:=stops 32 [0x3b2aaa11d44100887d6108d541306ca6debafe1c340235504c1b28bd876a751c14ba0bf34d1d900808ae820ed4da8b697435d566e1ea07ea28b2974474334d457445544534ba48a0989a9283a888da6a9ea0ea248621423d6552809c0a6841000793c5]
set_option maxHeartbeats 0 in
theorem stopl5_13:stopL5 stopd5_13:=stopg5 (stoph 17 231 [0x1dd80edc80edc7bc03ab01d99bfaf503af540ecd51]) (by decide+kernel)
def stopd5_14:=stops 32 [0x3323000245418a1a1f2c8a5a045d2db38b340232a02572200231a0255a22e9019c60dcd5343643703f494614ba1b3c1820118c0bfce6591ff04c9a1f22faab28bec1db00b5421b8a2e8ed86622820ad887e9244e964404530382caa71a0809d1453117555413074517bfc00fd5]
set_option maxHeartbeats 0 in
theorem stopl5_14:stopL5 stopd5_14:=stopg5 (stoph 14 237 [0x37e37f506822346baff31]) (by decide+kernel)
def stopd5_15:=stops 32 [0x11c402ba5521f43311bc4cd964205417a29827938a9a116ccc0051f2a840a061a5d0c71a68a4a48512e880c1627d351b47d46b0b145d08718e840a061a5dac1187431c59a2ca29174004caa6a34a86b26ea811772233b2c8259ad075d888812500091cfd9]
set_option maxHeartbeats 0 in
theorem stopl5_15:stopL5 stopd5_15:=stopg5 (stoph 6 224 [0x57bebf0]) (by decide+kernel)
def stopd5_16:=stops 32 [0x1af1196412cd1510ad007cb22a6811744170b05be195345440483e590dbc882dd0080db688ba502ed8103ea00f935a07685d867491f50110f9651e4374204bb849ad142081b5547700819d408ba206b143125b008925809714d351d52e84ba80a736484186cb044e19aca3995d0c00244fcd]
set_option maxHeartbeats 0 in
theorem stopl5_16:stopL5 stopd5_16:=stopg5 (stoph 33 226 [0xdf81e580f3c079e03cb56078e12e6615d40f1d5ccc13f03c767503c36627e077ea81e184]) (by decide+kernel)
def stopd5_17:=stops 32 [0x2e047288a7037dc84d0620e9349808da29030429f4820839401f526e0465514c0df64250620d3692022d54818554f916815d08c20d351309346ca9068902091b4231d043bac5a114e9278265a8fe4d11f51e420eea9d008f6dd]
set_option maxHeartbeats 0 in
theorem stopl5_17:stopL5 stopd5_17:=stopg5 (stoph 25 244 [0x28cf1ae7bca7bccf0b68d78b4410]) (by decide+kernel)
def stopd5_18:=stops 32 [0x10b534344061213ea48a1aa6843b9c9d159381a201d2500e6882028fc1a28699a199392459c53427b70b8c43890ac8a206dda83a833814d082130fc8ba935439c13808196e128aa28475104dc22030499f907526ad21008fc35066829a48415080c006053c5]
set_option maxHeartbeats 0 in
theorem stopl5_18:stopL5 stopd5_18:=stopg5 (stoph 31 249 [0x5ef368345a0c1a7fc41a7fc7dead0380d369345a838b45a3038c]) (by decide+kernel)
def stopd5_19:=stops 32 [0xb8b5400e3ad91351c545d11b4cd2015ee02102b4b82081fa2a43a5d101aec9ba8235824c0af6720b565511b60a1b268864e9256aa9a5013420899081057048a3408d04c84105c524003ecf8ca501326884480f8ca502cc11f09a4b5063f027f68413eb51750a70d3770c00fcd]
set_option maxHeartbeats 0 in
theorem stopl5_19:stopL5 stopd5_19:=stopg5 (stoph 22 257 [0x683a99efb45b9834875db993731268acfda23]) (by decide+kernel)
def stopd5_20:=stops 32 [0x120ce8aca632c821c9007c9b9055d1d49006aa806e873e44c7c550cb69a29a29200e9aca02790419d245308049a40122d6cd24082b142af2ba900323e59a42468046b2a920cd8b61932c8615755519f54d0a70128527229bc8dd08912c3a38ed669047803e5508850238add]
set_option maxHeartbeats 0 in
theorem stopl5_20:stopL5 stopd5_20:=stopg5 (stoph 18 263 [0xdceb6fea8ba3596dc6a1eeb6bcd10]) (by decide+kernel)
def stopd5_21:=stops 32 [0x926199342e5932c92bb0ba585cec25551d0429a3429d93050ec1b714c142ce65914a74364685964b94530e8649169a91e974a0d84a629354026647cb2e92825a4ba08334d14840ae86c891a7c9ae92edc08d56d25d0419a68a420246dd]
set_option maxHeartbeats 0 in
theorem stopl5_21:stopL5 stopd5_21:=stopg5 (stoph 12 265 [0x54ffd7b7e5fa5fb9837de39fef]) (by decide+kernel)
def stopd5_22:=stops 32 [0x1df60ac8a60ec271a5d6a9a483331610a646bf49840831fa2443c5316431c6c912114cb24081d9379043aaaaa6b2fd10876b2fd1e4014d99206b23be9748087b2c843b390a62a8638e92299099281a2016cbceb77452050e920c002e53c5]
set_option maxHeartbeats 0 in
theorem stopl5_22:stopL5 stopd5_22:=stopg5 (stoph 20 242 [0x198de759eea0e9581ff80ffd5d607f6a8346b59ff]) (by decide+kernel)
def stopd5_23:=stops 32 [0x1925908a24ea846859a17526c1223e437f70df5c37b6802259f8aee6920c010271141312a9349005c50b30c80f89a396c751309006aa166975265856601acb118a45d2ef2ed559497624a806aac42974d8d8eb0fb1875aab0db186596490600293c5]
set_option maxHeartbeats 0 in
theorem stopl5_23:stopL5 stopd5_23:=stopg5 (stoph 6 257 [0x1efcebceb1]) (by decide+kernel)
def stopd5_24:=stops 32 [0x1580323f4920916d0c304e8a132d9593514a35aa89932c924a160234df58aa18609d14265996b1074549f5aafd124c99642351304841401f2a9c1a1c0a24eabac529e430c134d0994da11489d51054ba11449d508d408ba18609a684c9da166c4edd]
set_option maxHeartbeats 0 in
theorem stopl5_24:stopL5 stopd5_24:=stopg5 (stoph 21 258 [0x10cd9d6082eac105d5d6085e042b66ab6bdaeb558346b]) (by decide+kernel)
def stopd5_25:=stops 32 [0x726aac941034501f00b764c3a610139007c05a54104e721f16792d50af5324d9b8104e4fca226ec99642105b2a86686bb26844b16aa95e895a97421c2b2c8e5ba69a956974205931692a401f2c84209425395a20945d2f14a5659ac1aec04cb01114b0402654040072cfcd]
set_option maxHeartbeats 0 in
theorem stopl5_25:stopL5 stopd5_25:=stopg5 (stoph 16 266 [0x4df71bfaeb6feb54fc10dc398219873]) (by decide+kernel)
def stopd5_26:=stops 32 [0x18bc316862b0fa0a73690d94f221c25e03ed20441ea0a6102e5101bc4e4e611841e82894f241ace22030c3ee16de02454d0c10308acf8e2012cdac90495d2f174ab2306c9a10ee7269514e3210ee7264e5114e33c834401f544529d0810e80fd5]
set_option maxHeartbeats 0 in
theorem stopl5_26:stopL5 stopd5_26:=stopg5 (stoph 16 270 [0x19759f5a75af5b741adfbec5bf441a35d6b]) (by decide+kernel)
def stopd5_27:=stops 32 [0x2032e9c9c43e82929023031e7c6518396cae63345b0f3607ade6595c41ac532861a1f8a21eae8778f4442e187cc30c61b1be9ae43874e6607359c570c0913e5320d4e65063530912e7d05ad2e2b865e3e68e616b22b3e38ae63152c8c298730aed0e512117312861c085c30faa2122d923030734ff1]
set_option maxHeartbeats 0 in
theorem stopl5_27:stopL5 stopd5_27:=stopg5 (stoph 33 270 [0xdba022db3f0117c08ae045b022d8114c02279bf4113cbba3ec115c08a6044b02279775bf41a0896104470340111c088e1]) (by decide+kernel)
def stopd5_28:=stops 32 [0x18a813a9192e829cd2c365725b28c6e8ae16a3aa61a0eb9fa88cb86b940461a27229568e71041e9ca29238e501183ea28a48e6ca55639c40a1193e13820fb60bcd31c4021c7e8ac6a55c8b5856ec8e1eb396860973a2879ad5101eb78f91446c6bae70d1cbccb38a50820b8fc7]
set_option maxHeartbeats 0 in
theorem stopl5_28:stopL5 stopd5_28:=stopg5 (stoph 18 219 [0x6072e039301c7811ac08ce0118c08ce046702358119c022d8118c03]) (by decide+kernel)
def stopd5_29:=stops 32 [0x79193d6470fbb94ac1401c7e2908acd81518280e52c1e0639f3893b8d2a5d09d48c4f5c313821cd4a1564129c4098b83e8ec8a190c320863f3ea048f6c7a8c764b98e505ae57468ef2d95c87e84b54ba3321e6caa083d5a6916a15b95d0f5bd38fd9]
set_option maxHeartbeats 0 in
theorem stopl5_29:stopL5 stopd5_29:=stopg5 (stoph 16 280 [0xf60d67d69d16c59f5a75e7473f128e44]) (by decide+kernel)
def stopd5_30:=stops 32 [0x3f0e0a15c1441c7e30fe181da7cd16070e81e7c711871e161817aab28e302fcd347652e8ebabf0c0ed3e59045ea8da2035d38cf15cb53411288ae16ad15577347a06a6d1a3c39714a0268e1f659c408e8e3e1b972f4a09e27863d205d139447600e3e691c127304c0f0e4e610c5409d78bd]
set_option maxHeartbeats 0 in
theorem stopl5_30:stopL5 stopd5_30:=stopg5 (stoph 27 284 [0x3de39ffbfbc49adba8d069345a36bd1068349a39c5acfa20d165d1]) (by decide+kernel)
def stopd5_31:=stops 32 [0x51a34d1510bb5ad02c7b1031499c36425d359465345d18426d652dda20a154abaca23e84bb8caec7364f446d1ba51b2cd0439ab6b268fbf10a0f1abac963e9413b5759247d2271d609e52f51ea3c2a8e38e04c1d145eff30c076581c335561f83b475d3d1]
set_option maxHeartbeats 0 in
theorem stopl5_31:stopL5 stopd5_31:=stopg5 (stoph 17 237 [0x3cf01e580f1c0786045f19824d8cc125c077e10bfdfef]) (by decide+kernel)
def stopd5_32:=stops 32 [0x562855e39c417b8e3e652150fb433ea14e0e6eec8f0b5381c4090ba18a1b23b25c310fa31fa29a9a6b0858cda4d44b5d2505381bee42683107c10a9c43e82b6b97732eadacb63e86b8ede8c9748265946d70a2443a1f32b2ba6d44c2431ed95954126d2dd68dd]
set_option maxHeartbeats 0 in
theorem stopl5_32:stopL5 stopd5_32:=stopg5 (stoph 18 244 [0x30127c094604a708251b3c127c2094e0128c093e011ec23]) (by decide+kernel)
def stopd5_33:=stops 32 [0x286856a85f239c907d8c79f19469d8cc26280920cf89ac97488105632a258a026c5241f638f8ca50275668265f46d70734404ea23e32ea08d0c7c471056628f98f90a1a33b8596c8f1843ae510ca31f348a18af15198b439d63b86630439d845308049a718870952d418fc7]
set_option maxHeartbeats 0 in
theorem stopl5_33:stopL5 stopd5_33:=stopg5 (stoph 9 251 [0x34688c5a233fe3]) (by decide+kernel)
def stopd5_34:=stops 32 [0x8fea288faa109b41d73e2c8adac7dc18ad347955d0d749fb9a30712a04cced3599467944b960965816ac2fd6109aa68eeb849ed1a34a240823e26882fb407c6564b2ca4669acc62da501343ea2b25c68a327288105707c0be591c1345c5245181011ae0f8122840fc7]
set_option maxHeartbeats 0 in
theorem stopl5_34:stopL5 stopd5_34:=stopg5 (stoph 13 244 [0x9061f9d0040b08082e040b0341]) (by decide+kernel)
def stopd5_35:=stops 32 [0xa48471a87a35289b2b368ed0429568d4b25e59ac7d2850d947613a6efc56c27d92792439299c274824e32790471686d24f9d1485430e3e4d1c70e94f25026e8f39b638e5168f22056c314f994508da2f28cd28ba15ece416ad54ae512ed2e85a8eeb0e9410d64d24f0b561d2828ed0fcd]
set_option maxHeartbeats 0 in
theorem stopl5_35:stopL5 stopd5_35:=stopg5 (stoph 12 246 [0x7febdbf042702138108cd820f8106c09161f9d]) (by decide+kernel)
def stopd5_36:=stops 32 [0xcd70c8f92c344eb1834da19a299689cc6409eb2479f815eb4c5a57313d20b4ea81a8c8eb0998c8da0896d11f32914a670c370d1ce3c890e5a671a74da89848736509d09946d04cea88f8ca6fe68e4823430e4e8ace6776711ed9bc877c5d887ab9847196887c64f24ae242bb]
set_option maxHeartbeats 0 in
theorem stopl5_36:stopL5 stopd5_36:=stopg5 (stoph 4 266 [0x11a31e7]) (by decide+kernel)
def stopd5_37:=stops 6 [0x7029745b5d508d0c54ba10e9c8e718364eb]
set_option maxHeartbeats 0 in
theorem stopl5_37:stopL5 stopd5_37:=stopg5 (stoph 0 191 [0]) (by decide+kernel)
def stop_d_5:=(((((stopd5_0++stopd5_1)++(stopd5_2++stopd5_3))++((stopd5_4++stopd5_5)++(stopd5_6++(stopd5_7++stopd5_8))))++(((stopd5_9++stopd5_10)++(stopd5_11++(stopd5_12++stopd5_13)))++((stopd5_14++stopd5_15)++(stopd5_16++(stopd5_17++stopd5_18)))))++((((stopd5_19++stopd5_20)++(stopd5_21++stopd5_22))++((stopd5_23++stopd5_24)++(stopd5_25++(stopd5_26++stopd5_27))))++(((stopd5_28++stopd5_29)++(stopd5_30++(stopd5_31++stopd5_32)))++((stopd5_33++stopd5_34)++(stopd5_35++(stopd5_36++stopd5_37))))))
theorem stop_l_5:stopL5 stop_d_5:=(LA (LA (LA (LA (LA stopl5_0 stopl5_1) (LA stopl5_2 stopl5_3)) (LA (LA stopl5_4 stopl5_5) (LA stopl5_6 (LA stopl5_7 stopl5_8)))) (LA (LA (LA stopl5_9 stopl5_10) (LA stopl5_11 (LA stopl5_12 stopl5_13))) (LA (LA stopl5_14 stopl5_15) (LA stopl5_16 (LA stopl5_17 stopl5_18))))) (LA (LA (LA (LA stopl5_19 stopl5_20) (LA stopl5_21 stopl5_22)) (LA (LA stopl5_23 stopl5_24) (LA stopl5_25 (LA stopl5_26 stopl5_27)))) (LA (LA (LA stopl5_28 stopl5_29) (LA stopl5_30 (LA stopl5_31 stopl5_32))) (LA (LA stopl5_33 stopl5_34) (LA stopl5_35 (LA stopl5_36 stopl5_37))))))
def stop_x_5:=toC256 stop_d_5
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 188 0x3ffffffffff 0x40000000000 (ofL [0x40000000001,0x1000000,0x1000000000040,0x40000000,0x40000000001000,0x1000000000,0x40000,0x40000000001,0x1000000,0x1000000000040,0x40000000,0x40000000001000,0x1000000000,0x40000,0x40000000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffff]) stop_PM stop_QM stop_C16 stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nx:=stop_x_5) hs stop_cfg stop_l_5 rfl h
def stopd6_0:=stops 32 [0x1d82b5b6431abb011819423e836d75d13988fb3aa5ea6e847037675911f90cf21b6d642efb30d551e56380bb3823ea180475905d9da447e02bc856b5960015c42303766ba23e9f603790e3ecd759dcb23e840b030d97431c5cd0035628fdd]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 97 191 [0x41435a713693404435863426821f01bb4ac4688b49a8d01a4d125f7de0c647efbc105a08b4a9b41a8d016ab410c1f7808c36b607c4607c10f887caa7e54]) (by decide+kernel)
def stopd6_1:=stops 32 [0x69ce0238186003eac846066ba31bc871b5d2ff0cf6f2162591f5f3a1181802dd22f2c8fa114e9c88660235d0c57ad34a8d3af674c78112fd975f0250759b5d9aea0c90067942027d0419d3453087653c0c007c4fdd]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 112 218 [0x2bd6a4f33daaccd74da5479f5c1d01b83a2037de03515f7e621ef6cafacf7d60b4440b5b3301043304f5d4ac2dadfa39d1f7f5e9be95a7aa4e4fb1f5d79e8269657a3361a73a30da8d7ee34d0d7455a0344]) (by decide+kernel)
def stopd6_2:=stops 32 [0x2002f10d32c8f2cfe11808115d6ba83e9f430c575aea0ea3e8638e9a29974e395940ae9f964230335d50b648cd9f5835b0cc046ba71b68623169a6b29f42303160b011818afd95433dd30cf6114b401aea047d0419d3453081dd0019f38fd9]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 113 199 [0x7ce00f8c07be003d3007b603d701e980f3c540eed6e0796adb81e393f0e0079603c301df80edd5e075603a7544fc2a078e2a07862a2b2a54ab656077eac0ecc9e077603b7001d7ab00ecc075e330a81c0eac1999880e9d99ef3dc3f3ea503a37beb2c0e6c0716aff7aad3fb8074603975700e7c3ef]) (by decide+kernel)
def stopd6_3:=stops 32 [0x4cc10dd438cb35d10d2fa51fb1bae42c8fa11ae825da14699ba9c9a0b9a7d28d0a3d87c757ce846bab18099e8600d74b27d00d02d772085a3e8463a099e865ba22e219d4235d0c58ac9a11818b0d808d6563013790c1a600fd9]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 116 245 [0x1208ae044b09d1608a6044f00896467e088e04370219810bc02199007e0886043b021b810fc0876043715d782199b010bc00856041f27820d80423020f8103c02138ac108d5e020f8040b00836041702098103c08162b004070ab039981c100d9807fe03eb01f381a201fd803f301f580f8c007ee003f301f780fac01ef9b04,0x404808c609a08be36822b8116c679]) (by decide+kernel)
def stopd6_4:=stops 32 [0x8092b018d75808c0cd7700fbb3a844c165da4a041256d5483eecebb1d30d0a118b4d7444763756832fa4802f5d88108464fa0833a68a61065d0a70cb02381803aae4d898f87439e994ea1043aaea67504dca203003ea284606d858fdd]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 122 278 [0x3fc124d58247814ff048f0adc6e65fa0cd4f3331d6c048b19bb75b9f999e8090e0048b4379a090e0bccd7411bc08ce2bd2dd37daf0f82358120ca5bed49ccce7556278023f80e023d8011dc08fe047b05049b5b011dc0235821d3bd047312e91e823589f4f7404730237811ac008c66c29d0e07fa5350740fc119c08c6cf43d1,0x7bc125d5a70f]) (by decide+kernel)
def stopd6_5:=stops 32 [0x12051b75393417309b47d08c0cd752005ea3f2591f4d7c33011ae862c754d74cb401aea027d0419d34530832ea668208755d4cea09b944060dd3f22844c36ba84a9f4495d30d16abb7023aada1256bad12401a1d0809f41065cd1250028fdd]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 51 292 [0x273a0fbc1558205cac6b12deb12e1343688134068709a1c04685c06a787141e7fc7d63]) (by decide+kernel)
def stopd6_6:=stops 32 [0xa317568231d50d75525e8b9840a33f1d3614ea11ae8228d6dad269f5d2aedc09b75569108c5a09b6bad1e5f49005ea13681084e8fa0833a68a6106baed49c08e0609b6d54839e00f8ea1181981c659ae88684da1a34b23e846ba0828c26cfed]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 56 303 [0x9e15a782d3dd2a07cb49ac137c9cb04db026b88f04d35609aeac134c099626a355b5fef55a72ea4049a0267821d08f404cf0265b3c131c098ecf04]) (by decide+kernel)
def stopd6_7:=stops 32 [0x9d4b2797498aa08a1773636bae87cd7a8bb9829c0df72134188003ea6841616ba2ee9f438c585aeb4d9647d6992dd0871d35a5d9b4202007d9a1479108425f69006ba302146869547d5071d370051ababe74231435d2ca00a85d4fbd]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 68 312 [0x39e09582d026887c0416822d11351a46492323048090899108d913de4c4894f799e1f0f81f0f85bca7a7897b2d04feb6ca83]) (by decide+kernel)
def stopd6_8:=stops 32 [0x4a8050235d04db543038dae886fa6da80b23e8868066d0a508d7451d014a0940f16db8bd2bcbe74231a758a0035d77e9650054cf5020528a2a3e8463aa16e980aa63d08d7411cab36846b209b496511aaa679084ea00fd9]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 89 324 [0x2a89b5da5bfdfd670d068c7e64fc8351a08173bf99f1e1f5101a9c5a4d0c0906934b7ebd4782cc7bfa7cf1ae3c1ac22253db1573c4e0dcea02d99a7cf3d15138344]) (by decide+kernel)
def stopd6_9:=stops 32 [0xc0dd71166796a508c5d14e420cd9a37e29808d75f9a1943a2d46c1b38665d08c0c592c046aafc50c3f6cabea830d423ba11c20e9a89c2401d950302cfd286ca099b436dae85dfa5da01a7d0163e908524fa09d3462801e93d9]
set_option maxHeartbeats 0 in
theorem stopl6_9:stopL6 stopd6_9:=stopg6 (stoph 104 333 [0x13fcf5901b5ead059960b59a4d36a35da030b06bcf0ad389581c6b2b075b621ac10d44cf9493fdb5e2d11688d36e658fcc45b1f9963d1b9944a31f988e3ea47d63c0f5516834598d4]) (by decide+kernel)
def stopd6_10:=stops 32 [0x3996f2ff17be703b8967b8a153ac87bb5dc1899d55167b2eac6026f2f419538f8a83ddd643c5842ede5db0060aa3f3887bb5dc072eaea856d75a9c03750b12fa198a1535d74142cc0bd556263a0c15458ff9]
set_option maxHeartbeats 0 in
theorem stopl6_10:stopL6 stopd6_10:=stopg6 (stoph 105 351 [0x9bb235c133e4db926883006d4a86c4881f41fa820349a12d011f341169344575a22d12b4d691183458c90d0406bb4a1f34245a08b41a81f45441cf06934051d720d026880a36e41]) (by decide+kernel)
def stopd6_11:=stops 32 [0x85c2855d50b5aeb54805f2ab223eac6026ea19aac860c6eaa1aa8c0aba86714007550a554aeaf8a83ddd543c558085d5d4e32b3790cd6533123042bc8600eb214aa99e5f1507bbac9cdb08dd7cbd0054143893f1]
set_option maxHeartbeats 0 in
theorem stopl6_11:stopL6 stopd6_11:=stopg6 (stoph 119 353 [0x195c0ca6059300cae0194c00c9e064b031d80f802ef902e780fcff064708190c0c7e0f80bb6059f031d80f831b838319818bc0c46062b00c4e550623030fb306132a82f180186c0c2e06132060f0305aa0c0e05f3660bee05ef02ef8f89060306ff70fa82f58176c02ff805fb02d3805f702f982a6417bc0d0175c0bd613164,0x19dc0ce6019bc02f383f5c05e303358066700cbe0e0c5e0066703318197cd80cb6]) (by decide+kernel)
def stopd6_12:=stops 32 [0x15ad758006750a50ca8faeb43fa5f4b354a90cd974e36d7a0ca9d343dc3c58546d2cba1e2736ada6d6d750c5bab55806f23a65f50bd9748dc32a3f2687bb5d23721756d2cb6ba6c2bd40168af954811f563013757a0ca9c7c541eedaa003c4284ff5]
set_option maxHeartbeats 0 in
theorem stopl6_12:stopL6 stopd6_12:=stopg6 (stoph 129 414 [0x14d950f8950687c4f103e2086fab3a83e67e34e7737fd03bda99e3adb069a6fb9bded76d0fe6fba0349a843a9ee78abb9e1c2dca83abe99e358757ddfd03e2d073ccf9699ee6f3a07d198cb4cf4cfa69aee6f7a20349b2d0388dff41169343a5e8fba22d12f507c41]) (by decide+kernel)
def stopd6_13:=stops 32 [0x18645808d64e3790c3aacb2102cb4a9aeb59a7d0c36ba226a9bcb5897d24cea71c0419d35f3af6e8a7210671d9cca4cba1a53a69465d1019d3439402f954d1069e873a9f436daee667518a1d646b5535d6af46ad00fd]
set_option maxHeartbeats 0 in
theorem stopl6_13:stopL6 stopd6_13:=stopg6 (stoph 149 405 [0xc0dcecc3da41acc20f8d01a5c0cd6cd27423c3eb73c395cf2a0dc60fa33cf0fcd006e315b0b06930333b34bd06d30367ab06ab03519034391a57aa3a85cb3e836f806db0934967d06af5783478198ded4dd2b3da6b4aa036b821d06d323303e7811e8367806cb012ee7a2b9e13e8365b3d1efcf5983503e8a89533c4573d15cf,0x37f81bec0dee006f327e6037981bac0dde01ba]) (by decide+kernel)
def stopd6_14:=stops 32 [0x22ae3a70335a0841a74295d32ea63a8231ad5668a3aae8528471d14738db50e53e840a6e85284047e3a86e5f49005ea14a811f451d838d052820c7e9af03153b029414a41974235504dd430cab011aa826ea1864d55423590400644ff9]
set_option maxHeartbeats 0 in
theorem stopl6_14:stopL6 stopd6_14:=stopg6 (stoph 154 448 [0x14d91472441f79b429bed29dcd3d624e0353eb22e450dae560344fac8b914a90699e8203436b677f06bcb70c744e0345a6dcf8f4ab04cd903699839eedc691ee691b5cacaf2dcbf462d66db47db9d788b5c828535e28d96f349f4138a365bcdcfde09b4169b46b82304da0b4da604881c4609b4169b404]) (by decide+kernel)
def stopd6_15:=stops 32 [0x1a16415297dcccea3143ac84ab06b4035d3052c86bf2fa15ad758006ea6069f4231d38cf43044a8d7ac4172cc046ba19a68810d6da4768ea21a19d35aedae91d966750e310d61ae59753243163f26846071947b174bfd43acb5bb5d43b2ccea1c65fe00fdd]
set_option maxHeartbeats 0 in
theorem stopl6_15:stopL6 stopd6_15:=stopg6 (stoph 84 228 [0x1383bf9383cd8117c0f2e04f9a7079316b6caa4e83c7ab2b549e0f16078b03c3806bf569c4bda9582077b5be03bb859856098e045b03c193acc1dfc03bd80777560edeb3d077300ede076b5603b5814bd07aabac3f045700ecea80ece1]) (by decide+kernel)
def stopd6_16:=stops 32 [0x74d1f422c71db4c0c365dacd0404e3a480375404fa71c0419d345308044b0d8219808b74e7ce2b6ba6506040b5d24cea71c0419d35f3af6e8a7210671d20c9caba1804a3f4d3074fa5197440674d0e50058ff9]
set_option maxHeartbeats 0 in
theorem stopl6_16:stopL6 stopd6_16:=stopg6 (stoph 94 486 [0x3dfc13c5ef068b527116d635f34139aa7c9ef1155ce6beb4e2593514c951e2d1c69ee89ceab59a17726a4a0f295c89bcffd6a64913239690f21ee9ff51e6b57e43f5abf2220925cca8eb0389dda28ce914e09f3]) (by decide+kernel)
def stopd6_17:=stops 32 [0x217003e55682ea11c0c61c5ccb291c10606004e7108aeac404be865752096a7508aeac404be8657442ea32f23ca67b133423020e29808522c4cb4046ba185e549a22ae3a70335a0841c75d32e8438e3a10200224fdd]
set_option maxHeartbeats 0 in
theorem stopl6_17:stopL6 stopd6_17:=stopg6 (stoph 122 499 [0x8435b070d18b4df4ccdb539d3346b6541823a8cb74156bb44105a6d6c10475c1010146bb69a0a33f169b5da0202311ad8cd1808309a0236ccfca836bea5635db80b52f13583ef26824e0a5da4]) (by decide+kernel)
def stopd6_18:=stops 32 [0x17023aada30d75344800a4a1013e820ce9a29840c31e0624165d763139b64308cb0b5501181981e6d773064b3aac6025cc0f34041bb607aa5da4a0430daa903258ea1043aa8f4b7528aaa09d943185c51000464ff5]
set_option maxHeartbeats 0 in
theorem stopl6_18:stopL6 stopd6_18:=stopg6 (stoph 153 537 [0xaabed7ed59d69d3da63a234ed7ed167d09b5a35675a759b2d2fd5bd6bd196d46b2ddf759d69d04059a024d04cba842a1593e8cba093e885625612ea78aa080e60b441a2b5f34042b12baa1ae6603421d3dd1548f4ff441568d65a97a2541bcd0126b36b176a3e8d0b4aeda221e80eb]) (by decide+kernel)
def stopd6_19:=stops 32 [0x80c00fd15a13a847590501da581e6717ce846bab18099e866097b5d48bd5e40007de5c783369f4b652e8463a099e865ba156219d5630135d10262d544bd011ae8616369a9a6813f14c1874c7432ea081e600fdd]
set_option maxHeartbeats 0 in
theorem stopl6_19:stopL6 stopd6_19:=stopg6 (stoph 128 532 [0x304a5824cc04af8255c12a6024ec12b6095704a9904a7ab092f0129608eb0128e09430127e093b049b8093304978092b0493823ac1584878092304898242c048d8244c120e0247c048d8245d584898240c121e090b04838240c011fe023dc95611f6023dc5611e608ef04758ac08e70ab6c411c6acac348f4237d5844384ac55,0x1306097f08090366012f609775425cc127e096f049d8097304b7824dc012d6095304b38250c12c6093f04938094]) (by decide+kernel)
def stopd6_20:=stops 32 [0x3868d83b5ba846ba09836d17b5f7f005743b43e846ba08c0d9b5d32edc08daaec7a836c8412f63a24308c5a3cb740184a0f20408ea3e820ce9a29840f31d1228655da4c24682087551e96ea5195440200793e5]
set_option maxHeartbeats 0 in
theorem stopl6_20:stopL6 stopd6_20:=stopg6 (stoph 151 573 [0xd6092356b09bf04db8259c6d099b04c98252c37e04dd855026dc12c6469b51a12660ac263c15095f27836b10256c123e1af3c09b304d780957048d826bd584cf8260c8daf094f04d5825fdee8254c122613d6134e094f04d18099f570bc251cd81336094304cb825fc1326a84bd8242c131e098b04c38261c12fecc25dc120e1,0x27bc13d609e7013c60f7b604ef8276c13ae1b59fa2e7e54274c1396a84b9809c704e78b096f04e1809cb0139e2f09cb09b2ad8138e09c3086d67fefac79612]) (by decide+kernel)
def stopd6_21:=stops 32 [0x1db00ba9b88fa616974625814e420ef0c7e4d4d9626baae9c6820274d14aba11d64140887e6908526c3a1575b157d4d5575b0d3e9c60259a15b11ac91ca5d08c0c202c046aa71809b2866aa6dec17b6ebf8eab00110ff1]
set_option maxHeartbeats 0 in
theorem stopl6_21:stopL6 stopd6_21:=stopg6 (stoph 152 636 [0x82d108799d7043333afca998dd6bf46d62b6b26b36a56da0dc6d4aa7b655b11589f80dcdbf942d8353328a4d590f795886b05a4dac59aed51d4896eb6adf482d95f95821359a9fa10dc6e6deca1ac108a90d1aca82d09a56da30bc5b12b44541950]) (by decide+kernel)
def stopd6_22:=stops 32 [0x235d7e686505f8d8b137d2e8453a2fe1983629746bc6300f90eb6d9082fac743fecba083adb342287ac5f5aeb64afa9baaeb63afa2fa9746b41326846ba088659b4235d0460adb5d186a82185b2ebe040efa07eb29b680831200fdd]
set_option maxHeartbeats 0 in
theorem stopl6_22:stopL6 stopd6_22:=stopg6 (stoph 72 650 [0x2b21e92b13f52a9e569ed89fac4f76ca95168b6a2706d7ef98d6a9d3ebf7cfae751f733f79580e62d6c59e62701cc4]) (by decide+kernel)
def stopd6_23:=stops 32 [0x3425d58e0288e0e3959c4ce247040c507e5938c58cacc04296c2db41c6566266246080956101a5d1861ed653850106c58e88042317453909b3434e74914d7673011d6430ce07e490817e00f9d]
set_option maxHeartbeats 0 in
theorem stopl6_23:stopL6 stopd6_23:=stopg6 (stoph 111 656 [0x55a5b4045a063a227e0aa88087bc116aa934b5cc57c4ac1cca88d551546d83ef0798bded952b0aa346fc12aa7ca88ef8220cea9f1268843349e205cccac]) (by decide+kernel)
def stopd6_24:=stops 32 [0x6611fb556cf6ea133308fc02022ba712b2fa195d4c891042366a365a7d08c0c002c4f808ae9c4acbe861654074d974e2c74d1596188b2ed604e9a48035578010332107a59a997440250013cd]
set_option maxHeartbeats 0 in
theorem stopl6_24:stopL6 stopd6_24:=stopg6 (stoph 109 674 [0x10e6d8464811b205ca99733f784d10554799357bc046bde21f504f7834db98172a09b4b5f8d40695475ccc2a9f8342b51cc15f0cd5b4d1cc73cf0aab4b680b65440aab31]) (by decide+kernel)
def stopd6_25:=stops 32 [0x53082dd7a0830d38fc03e5b6421c71d0816061b2ed60830fc7491c9f431c74d14aba100263f1dc85f6932ea408e3a51974406187d9a002450d0be8ceb590976690830c30fd644cd3c846ba71b6860bd69a4f2aeb68a7d08c0c116c04cc00fd5]
set_option maxHeartbeats 0 in
theorem stopl6_25:stopL6 stopd6_25:=stopg6 (stoph 144 552 [0x6600aeb150e15ae0aaf55070ad3055580aa7053f82c0c27e1c0acf055180ae757856f82b6c15960a9f540a7b05319b2a57a0158e0b742fda8056180c742bfcd8157e02bfc14ee35d0afb015760a731be852d80abb057bb32a27d733330af3544f0af305778ad3be15c60aeb0573b348a80571ab5ef1f5cc2a070adf066660fbc,0x2bc2c6d9d53d6162ef7416264161e0a1f01616a958583aa57e15]) (by decide+kernel)
def stopd6_26:=stops 32 [0x692105be8fa1a2483f2c9c6266085ba1b71196422dd0bb0cd347d52e885da17711bcb69a7d0843600faea3c87d08c0c746c041ba65d3135046126b4d1036ca1025dae881a7519d04b740125a020d023e84bb01060831fa6bc0c492c24d00dd]
set_option maxHeartbeats 0 in
theorem stopl6_26:stopL6 stopd6_26:=stopg6 (stoph 144 711 [0x8d1dad86d1b35da6fb5fe34101269ef051b5055814db98ab02cd782d46998560691d4471e03416ccfd57de553d7549eb01a9e161a2dae66536b0104330ac0682134330ac05a1b44073eb29b443311b5820dad1a8499240a4c935ccc]) (by decide+kernel)
def stopd6_27:=stops 32 [0x8d741346da3ba9f53a589ce118a82980852ac4e523a6baf81283acda00d75013e820ce9a298419743056c43f59742a219858c042a6c0425d6271a2e8438e3a102cba18e3a68a90c2e115d080131f8ee44fa5197440601213cd]
set_option maxHeartbeats 0 in
theorem stopl6_27:stopL6 stopd6_27:=stopg6 (stoph 82 730 [0x100d4f105fe56b1437e089ba9ded6f7a4daeaf4ac1b5f705a73b50446835b04df44ab12b2e6542bed4fa7e4bb52bdafcc1bee1b44697b35b05a3b44]) (by decide+kernel)
def stopd6_28:=stops 32 [0xa0ba2ce683056b534208755d4aea09d9434c7450e76aa196d9424db8d250208755d4aea09b952066c510302cea11ac86692902159c42359041ca00f9a422ba194d482aa9d422ba096d1dd44ed424f439d41d72689d6fd]
set_option maxHeartbeats 0 in
theorem stopl6_28:stopL6 stopd6_28:=stopg6 (stoph 180 533 [0x180bdf05ff82eec017fe04e17c60bfb017ee0bf305f782fac17be00be7017c60bdf571385edb3a805ed9b331385df82f5c05e982f3c17960bc705dd802f0c05df82eecd882ecc9c2edc14b6097b085cd82e4c05d980baf05d582e9ccec8545825dc2172e0b8f05d182e7c17360b9709db740b93005c7802e2d9e05c382a1c35c,0x20c47062184187eb7021bd5c0c3322f0c27060f830ec185e0c3306158306c061d830dc18660414381846ac305c061780c2b0611ab8838184e0308cadc0c1f018360c17018260303c5e17ce0bc302cf860182f8c177e0c13070c0b06078386018a67c302cab0c07060]) (by decide+kernel)
def stopd6_29:=stops 32 [0x11b605aaae9074d0af72e046d51141847aaeb6ba7d08c0b56ba4b53756d55f496505097d8f0a05aa97420870a302083a687dab6a27090076540a1016608f8dba8330f429c0df7210671d881e6880c0059d3c5]
set_option maxHeartbeats 0 in
theorem stopl6_29:stopL6 stopd6_29:=stopg6 (stoph 188 786 [0x3e9cbf97d63f72f42714e3aec4e86d66e667ca2325d371b5e26d76e630fa7feed18bd107383d668231acdef44ffc7379d14f3ab30daad457a87a15ee7c41f9981a4af50f45fe614a0b29dcadf35efd4c0f29f1a08e5b8d45d57d047d59d14ed886bc050f5576bd9a0fb4df6b18cb893ee453bdf2fe48eb46ba222ee78d6028b7,0xd0be1b9f1ad241a4d1da20e7c5cf61740d3952ba3514fccd3945673d573fe7cbc168d6243a9d382be8]) (by decide+kernel)
def stopd6_30:=stops 32 [0x1064d0b97029c3362ca14c046ba18985a6b6eafa9e6aeb6dafa9e2aeb6c97d08d743001b33e9ad1bca7d08d741183b6d48947db9a1b54209ab1d18a8465da4a24d0daa11826ad752047803eeae0478e2a7d4ef4135200236dd]
set_option maxHeartbeats 0 in
theorem stopl6_30:stopL6 stopd6_30:=stopg6 (stoph 93 827 [0x5ff5a7426bd0e0d6575e14b4e6dc0e9e553edc399f0681ccf8562501a9eaa19888d46952682705ad84d055a080e7824d04e15895194d35a5199014fef]) (by decide+kernel)
def stopd6_31:=stops 32 [0x2412347508c0cd74db57c8c0a6675486daaf2e9976e04755b4d749006ea809f410674d14c216183a70ccbb498481ac1faa8aba7508d7430cfb01157084a74d4f9627bb0e9589ea5ba10e38102c0404e3d0a7210601293cd]
set_option maxHeartbeats 0 in
theorem stopl6_31:stopL6 stopd6_31:=stopg6 (stoph 70 837 [0x8ad49053fea4be96b2adbc82a32441a2164dafad38b60353c4ac6b0e15affacaeb2ef9cfd45a56bfebac5765919afaeb14faff5987]) (by decide+kernel)
def stopd6_32:=stops 32 [0x300755c93141574ccea096e873a665508c25169a116e8658669a4a2974615668460614d60235904de43049b594fb45231761d29250602131b1481003e5d48811f498d8480831fa6bc0c632c31740a6104dd48182e4fa520098fd5]
set_option maxHeartbeats 0 in
theorem stopl6_32:stopL6 stopd6_32:=stopg6 (stoph 121 843 [0x70a74368344ae87465b895cee81c1b3fa1595cee8842b0395f3ba1582733038e609b66f4169b6774040464bed710ab2f053d6153a64ad67eb99d006958b667ccc03976485788ad737a399d1ac04]) (by decide+kernel)
def stopd6_33:=stops 32 [0x168035d404fa0833a68a6104cc133865099402822bab1012fa195d48d46e1446746df4fa118180259132822bab1012fa1881048d31f074d749006ea809f410674d14c20cba14e1a61faaba1c90c00fdd]
set_option maxHeartbeats 0 in
theorem stopl6_33:stopL6 stopd6_33:=stopg6 (stoph 104 860 [0x6da688db6ab71a2adc680a344d1997a4101a4d12efe08c06881832d88ac051b76c8820349a967808db2e890fc59cb6b4e0d46866ad33f3a6882dce9b43acdaf76db48768f4509f9b9db5561c6f990]) (by decide+kernel)
def stopd6_34:=stops 32 [0x419d3452829c8302822984ff6171b5d2875061b76591a114c27eb0a14332e9c6029cd3436517431c74d14c84d74686732c86cb0b94330252298ba18e3a68a6420ad608e58752d74a0d41894d555d32e857b97022ea804d40fdd]
set_option maxHeartbeats 0 in
theorem stopl6_34:stopL6 stopd6_34:=stopg6 (stoph 153 874 [0x9376bc55a0ddf275fe1bb60dd70575e575f6ba1c376d588375d9973b5cafea1b7eac2bea15f586e984b313fae22a2449dcd0739e654c95326d489e49424d53f33101b9e0dc727cad7155df0dd308372c19806e79566c486e5aad9586e3b34fc386e1ab0dbb06db93f6ca86dfab115e575e54386ddab106dbab0422a2cd076d44,0x378c83961bd60de706f1]) (by decide+kernel)
def stopd6_35:=stops 32 [0x3e420c2427e5974d35faa10ed75fabc8835d6cc981a201acb640cba18e3a6be7453211055d0876726aac981a2016cb60c81816714c1d5b09ed57410674d14c20172c12bb0ba585cec2550c00fdd]
set_option maxHeartbeats 0 in
theorem stopl6_35:stopL6 stopd6_35:=stopg6 (stoph 185 889 [0xb6d06a373c5644f5f8e8a35b12f5a762f64f449a7911bf2b99a7df384d6dbdfa3183416e3339cb4ae7d3a15d36da7fe39a7cfb68e7874699eb1b93a761b5d37289dfe4d36ab5db2daf1e68d0f871aeb821988f7f59b8d2fbdbff7cd00d60316615e7899f5a7af676b15795d7adbd2a3588b49b7bc885fd0d6b3db2b1d69db06b,0x1a2dcfc76bef1cc77fd634d26e6d8bbf6b069dfa0d3696b4fe3]) (by decide+kernel)
def stopd6_36:=stops 32 [0x760b304e9a8984803550b30c8baf9d58d75f3a0984fec3b3613eb0ec5875ec3ad6177b0bb583a6c43d621aaaebf1a085320c71d35f3a2837d815955d38e9afc6820cd9b0852aebe420c0043d3d9]
set_option maxHeartbeats 0 in
theorem stopl6_36:stopL6 stopd6_36:=stopg6 (stoph 132 918 [0x77f268e787c96208716d625c268666ad3dfc0db584ba35d69c4b8b3abbb5d7e992578d5f46b08995ff5e361daf121e56753f5f5cebebf06d45a753e3af17b67199aebc6de6bc1c626befd918de9913f732beb66d6cd4f881b45a35d64fa35e7951db589351b988b445b9eff126a34116f344875]) (by decide+kernel)
def stopd6_37:=stops 32 [0x6e746e546e344694fa11aed604db5fd512fafea493e84604eb5d44c240101f3aba08d76b026da415d7f5249f4835d24017a859a047d26964d7f1412274d7c04f15d890059d810600813cd]
set_option maxHeartbeats 0 in
theorem stopl6_37:stopL6 stopd6_37:=stopg6 (stoph 153 944 [0x4bbf39e24f5c78767a3cacaedf03bdc1e0e03c0d9cbf2ad2df0eff077db30ef707798c226609cc0eef576ffbe5f96c06d730499e2dae3ccb81c3e68b9f7ffac3bacffeab2ff4fa11d24ba5fa077388b89c1970e5e297e643b8c1dbe5ac48669fff3bff0ecf0d65aa5dcfd63d2b09ee68e97ffac3b4d9f7fe1da6cc1a1d9eac4,0xaa243cbc67e61e560faf3eb43650c9ac3c7c1e2603c9c1e46cc3c7d9878dab23263c8c90f17561e260f0f5ffe71f5878583b4ce]) (by decide+kernel)
def stopd6_38:=stops 32 [0x31166dac41c74d359359b4d344454085659b5e823aad604eca41810504eaa4113020a09974230235aa9beb0ded9d423811aeab5813b2906aa109302355d37b4fa11a09820774900447cea1102755d6eb240dd2fd]
set_option maxHeartbeats 0 in
theorem stopl6_38:stopL6 stopd6_38:=stopg6 (stoph 132 972 [0xd7db7306a7cc16fcae936ab71bada2668f6974ff4f7e69f318fceb2b2bd59f1e6b3a39b616b2b673e3592e856cd34ac912d69cbeb2b265a4ba094539bc9301c94325e514d60d13bd3dd33ac23d31d2b259b592e99e8c1b98955297a1479cfb215a4e5e9c21a6ba6a4ceb29e45bcd2bd4eab2a24663a86bce8697ee63f3c63f31,1]) (by decide+kernel)
def stopd6_39:=stops 32 [0x1074d974e34d5096283aad18eb01044401f5d700104a129d0825623eda11160235d38db5295aeb76a856545e2b19e6d282b0a06a0c350162b5060875ae98db044dac988aaeba7033423818609a6ba099610eaed0422600fe9]
set_option maxHeartbeats 0 in
theorem stopl6_39:stopL6 stopd6_39:=stopg6 (stoph 82 993 [0x1f59db244feb4f98935380d2f1968341697cb4624f533ebf0f06878d72e90abbf50e0aa22704fcebef127d6563375b999ea1ea789e483af4ebd22d66eb4cf50f453db33]) (by decide+kernel)
def stopd6_40:=stops 32 [0x2e09bb6a8451561d3080b7b01144d81ae81156066b02dd9715745be83ac86bb144541143d874a0f920c08ab0335816ecb8aba1f212aeb2406d74ed54fd508332cbaf811d3669ca0c106286a820542d8084d200fdd]
set_option maxHeartbeats 0 in
theorem stopl6_40:stopL6 stopd6_40:=stopg6 (stoph 101 1001 [0xbc6b36a55d6b35a9f0ba944a6b8c14aa6a6b2b88cd49a2a836a4348558392a8dac53eb7c92a24135895d46aaa09555242a20abcea6638d3ef0ac4fd38d609f835eff0e26796a9f0f5]) (by decide+kernel)
def stopd6_41:=stops 32 [0x14d3a41d3a6be1008771f083d5e4d75f083271b834402ec842080f83a6100b751465aebd0b485bb8dc27201b642640b73e0e98415742dc2bdd55f9a40ad74edd668451761d30826edc0816e7e5574c2026e00fdd]
set_option maxHeartbeats 0 in
theorem stopl6_41:stopL6 stopd6_41:=stopg6 (stoph 129 1010 [0x2bdfe0d169355aede964dfe565624d76acf90e9a939c253184d6289a8d76f1129fda15b7e5348748f49f7df0dcf2535ac5bf1ab78f9332b1a8a34ac463331692131e205cc5a4a4c7d799ef11376591ab415b516832b4e5e48cb5a70db59772565dc8272bcfd6565e482867fd69c4]) (by decide+kernel)
def stopd6_42:=stops 32 [0x2d2fa3467cf8708d1078fd0419b68a420bebc0d399e4237504a10195942301303379d0c10dc42f5bc845b33785e2308ad3c8451f4be2f2291bc228eb0a36c20760acaae88aba74d20761dcaae8668420013cd]
set_option maxHeartbeats 0 in
theorem stopl6_42:stopL6 stopd6_42:=stopg6 (stoph 99 1032 [0x4373eccfd1b0e4d3461b956db82d87259b0ec9eeed47bc3d2350ec83ee2b487651b0f4826d10fc3b223046830d490dcfb049a8f7186a4468fb11c2f22d4db13cfc33f199fc2d239a71eddcc53d60debd4e5443daf9791]) (by decide+kernel)
def stopd6_43:=stops 32 [0x32e65b1856c7499cd204307e335da194c84599906b737e9945730c61b8dfa62170c3e1b048af331d19c5705eaade860818dcc2f47d8b5915b3c8459970c5a7985ad1cd72accc71239a1c1031a30116d8f9c772fa2127cf874fd]
set_option maxHeartbeats 0 in
theorem stopl6_43:stopL6 stopd6_43:=stopg6 (stoph 112 515 [0x83708678432c108610437b10d70863842dc21a6108708678430c107ed680865bd88638430c1076103f085f842ec216e10ab081d8420c5441fdec429c106e107f26081b9bf8859842bc215610a75440cc213ef74c2b5c10a356a213e10930843863a4426c212e0424c206e108f08458421d51083083f840cd6e7b041ec7b33f04,0x10cf22b8d1bf8212e084f042581093086f86fe08478437c216610477b10af086d8422c108e0]) (by decide+kernel)
def stopd6_44:=stops 32 [0x2809810e12301f6a04c10e852539c10e76514c209ce627371861196ce5aabb9dd96704d1c3cdab87ab47bcd54235704b9c4065c7c4708dd4118e87cca32e82923ec60e6f2512611ec1303cd81eac6ef6b779ac845c30fdb]
set_option maxHeartbeats 0 in
theorem stopl6_44:stopL6 stopd6_44:=stopg6 (stoph 132 504 [0xa6113b0435a3c7086711733238226e11330891bd88978446c22561123088b811270891810d7088f811130088d81117088980434c0221e10ff08885843fc220e086308881843fc0867843ec0810be043ddec216c21e60214c7b104f087780e209ece0825bd821de0439c21ae5510eb08718426c21ce10e308698cfc428c213601,0x21fc10b6110b08338441c226e10634710f335b21f087b08a98441c229e114b087b8450c47105f08a3844bd1c450c21e6105f089d8440c10ee105b087f844fc10e61057087d821bc20]) (by decide+kernel)
def stopd6_45:=stops 32 [0x8b50add2f87ace55b58c04b981e681eb792eee57c4255b7497ee046af6972be5ae3fae70af9798fe393e820cd3c521037de065d38f96c6643cd775213e9168ff4832506046d02065d047a9dc2d5abb46aa116b940460fc7]
set_option maxHeartbeats 0 in
theorem stopl6_45:stopL6 stopd6_45:=stopg6 (stoph 108 1105 [0x6b6822fe119f02336118b08c1b1a0232e0464c2306d688c78cf40462c230e11831cd6c35d956445fc7b045ec7b6ca927c84a1315c90ec59247b28c88bba2c98f9464116f4a524bb29cd49f51511734a9222de52ac822d6a853a4ad316cd7174c5f3ed8c24456d18cc78ca4459c22c62f116308ab8e74457c22b68ee41f622ae1,0x9688c38ad3554460c234]) (by decide+kernel)
def stopd6_46:=stops 32 [0x55a3f8a4907a0274c237a8107a0a48e5f511c1558fe62327d04482b7a2287f0539b586c984f6293f9c232bda219fdbcc071fa192293f4411fd484fd0c923f4660f34ee5aeaf8d1ab65e6afbc0439aeb78a25aa5f1990f355704b83d4fcf]
set_option maxHeartbeats 0 in
theorem stopl6_46:stopL6 stopd6_46:=stopg6 (stoph 70 1122 [0x113ed631911bf14edbd74d11bb4788dba3cbf6de33931d8d248f97daedb1f2fa9c6b35c6d22366c6c6f333bad11af471337a67b1ccc752235e8ee4ce3c98f6423e98fe47d899e83557446ac267b6fec11a70808ed1]) (by decide+kernel)
def stopd6_47:=stops 32 [0x400c76f24ee3f5e063a929f3aba4709fb61c6f42ac1063e5e89e3f8559047e5b29dc23370469c2ac4063ece89a3f898b857dbe47f1c9f44021313e671a557ee1ee25f417b704bcc7d3e8e3b458c52dea467d44b0dee3f980c55f51247fb81e6f7]
set_option maxHeartbeats 0 in
theorem stopl6_47:stopL6 stopd6_47:=stopg6 (stoph 53 567 [0x11e30711df08ed804473c0d11d7088e5838c471c088e984471c2239e11c709fc4472c238e188e181a22386126836c1ac6b1f6083dab117b47883d84]) (by decide+kernel)
def stopd6_48:=stops 32 [0x20d2b1fa0bd98fa7d04642cbd48d7da49dd20463734c08cedf560a036b60f1399a4088b1012060c74689dd066d1bf51bed3e9a60462c60257af02a5ba8d2a097a190a1dea7d48f031cff5]
set_option maxHeartbeats 0 in
theorem stopl6_48:stopL6 stopd6_48:=stopg6 (stoph 44 570 [0x4938252c01dbf84a38250dec47cc23d6093f362623ce093b08f78478c93f623d611e77b093708ef824cc049786c24ac0124e0478c08ed816c]) (by decide+kernel)
def stopd6_49:=stops 32 [0x11d04a0a50820cce0839598cd30237505d159771e6d66468f67873b488e82807c6b08dcc1303c7cc7b91d23fb8cde82bb08698fda4709fba1caf412c65e393e820ccbc37d083c4fd14437f8fe11031be34a336fd]
set_option maxHeartbeats 0 in
theorem stopl6_49:stopL6 stopd6_49:=stopg6 (stoph 71 1142 [0x122b0244ece2426122342d30bcab56619c487c2436862619912170909bd88f9bd8240e11ef090793120f0905a1a911eb4372240e0479dec11f30901a1c987661e987e48824047fd10481c388f780e9c432445223f688e4047dc562a98ae63c91]) (by decide+kernel)
def stopd6_50:=stops 32 [0xb87a81f398431f5f5c1c7f046129bc274f207382afa8b23f8e3f447432de8ae1c0c3808fe7a32fa8aa114c7f245048de92833988dcd9c46c7b9ea0dcc90c4208f53b92fb02d5abb46aa698116bbf1ca0260438603ecd9c4023c393e5]
set_option maxHeartbeats 0 in
theorem stopl6_50:stopL6 stopd6_50:=stopg6 (stoph 65 1157 [0x10dcc7932d27dad3c7872451a9c3930ecd65a4fb1d3c787a63c3f29c41310c891db38fb8864a891ba2291a8925a229ac47224761247091f8490caf891f848cc2476123744f22466122f0915a2498a24974af53f891381a245ece4fa24461]) (by decide+kernel)
def stopd6_51:=stops 32 [0xeca7708dcc14460e301363fc31a99c3a73041caac611ba8260d945ed3ab01830e7dc47047f1e14dec072ed04a78ecabe1daae8457c17e5bc7647ffc312d845f412da3061d3c9e0c55f5c24fee19191df9a5f516c7f0d73cfb]
set_option maxHeartbeats 0 in
theorem stopl6_51:stopL6 stopd6_51:=stopg6 (stoph 112 622 [0x4fd827dc84fe13e6127707eb95f89f99c4b8b303f9fd817049cd5f6153dc49bc05ccc4126b7b1126701703e3ed67fee24161124f09318b12070927ab89fb1263092f8125b024be2f125b360929adc495c04d4c49a3ec4c0b824a6a8827ec4493dec4d67fee24062fe3e780892585bf]) (by decide+kernel)
def stopd6_52:=stops 32 [0x88397a414008b3e63087428be082b621f6b2271ec1129a338434b5c40472eae1602921080a77dcb38e0a7738608c18f180f0b040c73826038fb28f08ee39751488babb9dda6752730260d1c5ed03b2d5c3b5aa846ae09836717bfcf7]
set_option maxHeartbeats 0 in
theorem stopl6_52:stopL6 stopd6_52:=stopg6 (stoph 123 629 [0x24ee330e098144612a3025460a1f57332bac286c156ccc3fffe24160a1738335d7e14260a0f027fcc23c4a7c56252e03c49ac24ce22e66474252612770903b38f12673666253602e671c282c54281c05ccc5ec0b95a129715fb129309478a20bc401f128b7ff894384a3c2516012870af8939844a0c24fefff1ac280c2013fe1,0]) (by decide+kernel)
def stopd6_53:=stops 32 [0x1b129945f1af34ab678231b1f3c9a37c7fc1237920eb1c7cca10c9517c6b772cf34864aaf87c8bea3d8d69a4cf0443238fb6b4a5e693ea2faeea52bea969be1076d3b9a40843e8e1e06e2bea95a0ed90faeaa523e8ed86467dc52f00f9ac1386a339280d9425c7236ee8110feb]
set_option maxHeartbeats 0 in
theorem stopl6_53:stopL6 stopd6_53:=stopg6 (stoph 33 649 [0xe751afc1168b4683c3cce66027b02e66d9999fb]) (by decide+kernel)
def stopd6_54:=stops 32 [0x9f5f4a04aabe8c63f84af44fa406779c4ac8991220813b4fa314c53c9009a4be6e65bc3643703ed68c20dcc7f0d9e08201188f7c022db1f1c421a53ef7a17e393eb77c214cb0362698f87e9f617e34e9f4717a2ff391ec424d35b8435e81b134df]
set_option maxHeartbeats 0 in
theorem stopl6_54:stopL6 stopd6_54:=stopg6 (stoph 38 655 [0x5b05a2556104a9c08953855412ab2f712a719f88ea2df835333316fc]) (by decide+kernel)
def stopd6_55:=stops 32 [0x734be84bae91878ac1334f217a719b5e313312045b0192c98acd61b1f3a825334ce1329bca026043864f05d19b5c2db8839bc923a7bf8d6c27dbcd265b7c99d4ca0c6b61225ec628e87cf2e0df14b1c9f4b6ce26f7113c359d1947ff812adf]
set_option maxHeartbeats 0 in
theorem stopl6_55:stopL6 stopd6_55:=stopg6 (stoph 42 664 [0x20feb70cea19ca917330a9b261516130a8b034603416c16a60b60834617dabe3]) (by decide+kernel)
def stopd6_56:=stops 32 [0x524faf933751b54715408f47134d4bebee944fa094203363edae361cd41c4ac899122081e347d08d96e858a9ca3ea9b9c56db0d9ba8589e3a11ad3ea9aa66ea48e9f4615b6847b0844633d20d4fa50635d0916cfd]
set_option maxHeartbeats 0 in
theorem stopl6_56:stopL6 stopd6_56:=stopg6 (stoph 49 1056 [0x2df20258612cb096384accb84fbae52258659c4afc5b8b8c895f84aecb94aa895b804acc255ef755f703ea2e722e720212e0423c0845adc4]) (by decide+kernel)
def stopd6_57:=stops 32 [0x53f1fc20514f482f4526f346f93ca29d9c4de26617a9ec72ea293b84b8c6c62669cc31d43027c22cf81cba8a5dc32d3384b8c5c7984cd1cc23e433b3c93ec6193a7908140c347175f512124ea18e36d149f17d0cb41856ced]
set_option maxHeartbeats 0 in
theorem stopl6_57:stopL6 stopd6_57:=stopg6 (stoph 34 1197 [0x1ff97ce5f497d643e6fb49982619bef39b667533f7e25f99337ea5fb91330]) (by decide+kernel)
def stopd6_58:=stops 32 [0x47b7a1d23f46109b5b53f44b72bed0ee9418b3c12060915bd1c47f0911cd47d05d19b5505412ef18818c4e610651280c88de8e3e8e3a4266e368f61f211ad840a06187fabee321fc31c69e295f09f5f692144be20334fe81fefd]
set_option maxHeartbeats 0 in
theorem stopl6_58:stopL6 stopd6_58:=stopg6 (stoph 62 686 [0x3d897184b1c096f84b9c25c610db17896f83896384b6ded312c31ec4afc9886582bfc015f612d7085dadfda6257e419c04b4c6667012cf1999f3857982bbc0c60ca83]) (by decide+kernel)
def stopd6_59:=stops 32 [0x81f54392adfd07685d866d679a83eb113daa1abe64e3f4204bb09356708206bba3b8fe33ae15f7231fc67487390a020c2750496393e8819ce1892d008925012e296f4751fc20e327d0972029cbac20c365044e197b4731fca24e26f1712fa11e30f2cfbb]
set_option maxHeartbeats 0 in
theorem stopl6_59:stopL6 stopd6_59:=stopg6 (stoph 65 704 [0x3ec625ee112f303448e284bbd5ccc4238d7e20d14f5a12ef5733113f10104bbc26714fd3c76c104bad9c4fc44a8d512eb08dda2f]) (by decide+kernel)
def stopd6_60:=stops 32 [0x22a3a5f8818abea3d8fe1aebd84ea7d545607e8e5f312327d04778a8856a3d84a0d6ed23837c54c7205c64239387d08f6f43a4beb490b74a16ea5f105c282df0c9bc546427b0814f8af84f9fa1b6515f2dd1fc36fa27d7cf2817681079aef]
set_option maxHeartbeats 0 in
theorem stopl6_60:stopL6 stopd6_60:=stopg6 (stoph 31 722 [0x16fe0b7b37e16ee0b7305b782dbd6e67e097f8bc4bec1c4bfc16d64c2d9c16c612f3097b82d7c16be0b5705ad82d5dec4bec16a61]) (by decide+kernel)
def stopd6_61:=stops 32 [0x4021c7e65d4c0a7037dc84b080c41f2711ee0467314c0df64250620dae92022f348b8c33e68665210a9cf720236b44c2478c10728e3e69dcb6884a502fa118e1841b6a26126ca1fac14fe8a0431eed]
set_option maxHeartbeats 0 in
theorem stopl6_61:stopL6 stopd6_61:=stopg6 (stoph 113 744 [0x33709ad8133309ab84d4c05fd84cfc17ee04cec17e64e266e0bef09a7b3c4ccc05f584d2c268ef60268600be7005f1813433605ef8133f099d84cdc26666ccc2f6c66d999989978487dee749132b67fb04c9c24361132300898bb3cdb5e26264c4c7c0a7131b0898583898b84c4c988983934c4c3c26161307090b843cc26061,0xe09b584d8cadc4dac267e0133b09b3804d8c26be1]) (by decide+kernel)
def stopd6_62:=stops 32 [0xd199b459c5284f6c2e310c4851ce186dd58dc273880438fccba83302942084c3e67d43dc39c1301032d84a259c237304a101824cf98f50f7a4098709ce9010e3eb2d210a8fa832828c904103e01f65ce15239d94bdc1284195a0f83ed81042a08fe7]
set_option maxHeartbeats 0 in
theorem stopl6_62:stopL6 stopd6_62:=stopg6 (stoph 74 1243 [0xac48f49f73dd291d3975247565076c75a4068b49aebcbb126d86bb32ed46bb522ed4bb72d8ee4a0e6d776449a27f776446d8edc82d77241a9bbb229870687b4537725dd91bb920d1ae0344]) (by decide+kernel)
def stopd6_63:=stops 32 [0x2069d5b5f9a50130e1420830083ed5b5e91384813b287eb053c72420275418f66d221384021c3da9c6525a831f027f50827d567d429979bba6f85a92bc3090a758870d3c50d37843b3936764c0d16d718f6882028f8bc50cb7880cc8feb]
set_option maxHeartbeats 0 in
theorem stopl6_63:stopL6 stopd6_63:=stopg6 (stoph 89 1233 [0x6ae5e990e2786af0e27be3ff13cf1627b613bf35921c4f5d9fda27a613cf07ce43a1c4f2c278e13c309dfb30e27766ba44edcd7cb61226d66c644d9cd9489b19b39a89af86d24ff89d78ffc4e7c27666d644eacdb489d3813b30dbc89d784eacdc489d186e644e6c274e13a31ff9ff139f37722736139f09ad9bc9a89ab9bd91,0x13eb5be7e689eb84f4d1ba40489f384f8c2796]) (by decide+kernel)
def stopd6_64:=stops 32 [0x84da7b469a10e79404d0f8da11a79e7b0bed7388409dae1450834f1434dec975888cdb4ad50be53787d8c7ab6bf1ca0261c28410503ed1302041599df8e48a2811a09470a10414d8907db3387ea8a0a7acf04e52ef]
set_option maxHeartbeats 0 in
theorem stopl6_64:stopL6 stopd6_64:=stopg6 (stoph 114 1219 [0x7fe4c50acee48a1384feccbce7168a1584ebc2836662444f7d9c509c282ece227eececbc8a1184fcceec89f78da20507c27ae0e83b312edcb41228260506cccc8a0b8da282666a44f6c26281e13ff0a0584f4c280e13ff09f999b97724500c3392280e140366227e604ffc27f659d9c9167244fdc27e613ef09e789a9a627d61,0x26287e144b0a23801e73b92283e140b0a21850fcefbcba2876143709f1850cc9bb7228060142f0a098ffc50bc2786140734335e2]) (by decide+kernel)
def stopd6_65:=stops 32 [0x25d9be512e504b28284bec78502d585fa842641dd6276b093d873ac1d75344eb6bbb94f1094be15ecb8116b94a0af9c48fa15e9c82d51dcd302146ba4be816ad13e88da6f259605ab0be58e5662808bf4fcf]
set_option maxHeartbeats 0 in
theorem stopl6_65:stopL6 stopd6_65:=stopg6 (stoph 96 1299 [0x2fe6d27d453a272bd5f0fa7f69795ea711ece929265c8b4da5e1d13e8a01330af84fbaba6be8afb3449f6bd38d78c8f4b71cf0e33126dedc48c90f9b473fd82117315c883c92f2ca712f4e1d380f39e59468a68d25d3bd051a5fc531]) (by decide+kernel)
def stopd6_66:=stops 32 [0x4811edd4f2d15243a505023f423c3a5494f9d479d5fb87b89a8e3af6e09a945a7d7374de2b679c46e0c53edae6a3f881e54fa2363bc8057a81041029f3385a8f7b82081f674871fc406ba6fd411a82416a9df5399a7d389575cc55f72f56dcb52e857b3905aad728572df]
set_option maxHeartbeats 0 in
theorem stopl6_66:stopL6 stopd6_66:=stopg6 (stoph 69 1304 [0x2966014af3bf23bb2295e77a452ac029561df9f747a39e7f4529c08a53b3cfefb287457bcfe8a519dd977a5df94d37825e1906d486978a6875355d78e5e49af26abfec149f7b57fdabe29360525c43c8a4984]) (by decide+kernel)
def stopd6_67:=stops 32 [0xf545c51d0c7d3a5209bdd04be8409824a707c9e48e70cb1c8da14f2851f33aa59be10cb51cfc387a647a26905167e8437c79c7153e8e3af6516bed23dc23dcf506902074a34502838a8e768e7283ce826a9f423c2a43a4ff5]
set_option maxHeartbeats 0 in
theorem stopl6_67:stopL6 stopd6_67:=stopg6 (stoph 31 828 [0xd13575868b8344c1a2600d03068181a296614af0685852dc01a0e0340c3619fe014b30296e10]) (by decide+kernel)
def stopd6_68:=stops 32 [0x1602a5ba9ec8e4fae9e656b3b4716b11f4445f2e7047ae9bdd353e927cdd4854723ebb127ce8e42a69e3973410668f141bec1f8409c3c4858c9adc66ba4aacae14e0831f91c72ba824ce8e4ce19f1f2b8da8e42c4048e968e928e8e42e2e8afd]
set_option maxHeartbeats 0 in
theorem stopl6_68:stopL6 stopd6_68:=stopg6 (stoph 33 1236 [0x2b829860eaf8a618530c297e14bb268bd314bf26297614bf0a5d8baf135f7b16fc5388bd17a2f]) (by decide+kernel)
def stopd6_69:=stops 32 [0x20cdac52100934245af6e0dfa439013a3f52221c7c75a40831f4f2b1055e3fb23ed24647da4182e4f95c3157d08d5dc2753e910a872f52419b3b25ee317da5616b86454d475547531574ee65e393e8cf8a4deea29f42a513752f71cfd]
set_option maxHeartbeats 0 in
theorem stopl6_69:stopL6 stopd6_69:=stopg6 (stoph 33 1244 [0x62e44e2cc6489c38e7d6364531cc7489c198f963e5b073b1f22c7c8c84d6c94b272ca49ed95965a63c71]) (by decide+kernel)
def stopd6_70:=stops 32 [0x2d2384fa897a820cdb452104fb91413e04f9f2e84ea7d1cbd49066cec97b8d313e821c94de4cf311f17709f1574eae15f24bb8e1fa1cff1abaa6a770e709f4c7cea296f0a70cb4ce49731c7c8a68a43a4707dbc0412638ff9]
set_option maxHeartbeats 0 in
theorem stopl6_70:stopL6 stopd6_70:=stopg6 (stoph 57 1251 [0x5f26b8becafd2029a65fe40fc4f98a65833b0f2299ecec44c76febeba27ce298e14cf3132c54b1522c5c91d8a962e58c963258d90cccd8e963e4163e4532cc7c887]) (by decide+kernel)
def stopd6_71:=stops 32 [0xeb6123cfeeb207522529ec524228341298a4ee18a83ca813a9f47b58887375647da68c9f499c126f7497c2bd9702357a09695f1c9f410669e29087c57dd5c3e84606f8d74f6f22372084a3a209fa0fd]
set_option maxHeartbeats 0 in
theorem stopl6_71:stopL6 stopd6_71:=stopg6 (stoph 39 874 [0x544ce08563895014db56d8229aea8a69bdc068b49a29b60da8d14d72b4bcbc4b83]) (by decide+kernel)
def stopd6_72:=stops 32 [0x64bdc65f49ec2e53b8a4844ae8fc31c6a7d2e9148fdd8d37a25ce14e394086a536973a12aa3f0a70428f97bb08fec8fb0a78c8fa08336d148406a57d75f3fbae8ee2921143a052421b74142ce4f6292117e1b23429ecb94523f0c922ef]
set_option maxHeartbeats 0 in
theorem stopl6_72:stopL6 stopd6_72:=stopg6 (stoph 64 880 [0xd639ff114fb0a7f853dc29f614f76788a779314f31629de14f3058a77875e229d60538cdf8fb8a73938a71853ac82c53ad5e8539c2714e315042a219c44bcc29be1a88a6f84bcc3]) (by decide+kernel)
def stopd6_73:=stops 32 [0xece8ecabebfa843afafebc97d6481a319796877c9f8879bb8440e1f2f1df1fc8087a7b79f706f8a48410e8e4291dc31c6d629213240a4841a28f618e36d7bd14bebdec28c8fa482e5b3a49864de242172fb]
set_option maxHeartbeats 0 in
theorem stopl6_73:stopL6 stopd6_73:=stopg6 (stoph 66 1343 [0x23a7b7daedf63d773adc4d71f5d639c1b9c41b9c5adc4951b992690d21ff70263eb7065ba959dbb96f25bd96fa4869ab7f26705b9f73ae04d71ee0c8b4731e770244dc191775]) (by decide+kernel)
def stopd6_74:=stops 32 [0x125dc72fa9328566293d93f9d9a7776d149f49f4ec53b9d79d6a0bbcbb53da4ba24aaeeed69f49066ce3be291f8e17b09af2eb2de483273c21495efb5c20418faac43c523d8638bac484527b2040e9bf9043a7770adbf9843af6fe7c9927b8ced2fd]
set_option maxHeartbeats 0 in
theorem stopl6_74:stopL6 stopd6_74:=stopg6 (stoph 55 909 [0x1d6e8fed0eaf09db83aac2a36af151b0a8b83a8c2a2e0e9f074dabc39fc1cf62ff3ce1ce60e6f19c39ad9c399c07318397c1cb6ce1caece1ca6761c9e41c968e275e46c7d635c789d584eac31c6b8f1]) (by decide+kernel)
def stopd6_75:=stops 32 [0x557575555154d15450f7c723ad604db5c2bafea897d7f52413a8fa89849033a8276f66d44442a121caea087b4f74f8da4835471f32aa79126c1223e33846b4737f66708d04d1270c8e11a09870d3d11e77f2920c38f9b472d3f1c5e8a44f7]
set_option maxHeartbeats 0 in
theorem stopl6_75:stopL6 stopd6_75:=stopg6 (stoph 70 942 [0x575e61ebac54ad989e1a3eb8f13bf09dfab23f38f8f2e385e605ccd30eeb0a93813bb562a461523077393f62a3ecd277ff1f585e987698a9ffd38e2a3eceffeb8fac52fc1da612bd676b8f1]) (by decide+kernel)
def stopd6_76:=stops 32 [0x7755b5dcd7d7dd3751c85594083314fa186098e8265843adb444d748277166d08e1ae843a725d592068a7904222cda69811811ec1056ea196c560488fd944153e9a60466a6046abad62408fd942353e924438ff5]
set_option maxHeartbeats 0 in
theorem stopl6_76:stopL6 stopd6_76:=stopg6 (stoph 46 962 [0xcc8f49663d259aeb4966388a958454cc2a5e33b7c3d7589ef9df6b8facb104f6c21eb1533678e27b618a8f8454bd9c43c7]) (by decide+kernel)
def stopd6_77:=stops 32 [0x9464fa11a890484151e247724ac29d43f5053c2650094f56f7870f758136d4484869d3a8e78541c1a3c1a3c084ea0e0d3e8440d75dfc72157d02027510110a0e051df4721575020275100f6a12757d77b5b5de51ddc727540ab6fd]
set_option maxHeartbeats 0 in
theorem stopl6_77:stopL6 stopd6_77:=stopg6 (stoph 44 971 [0xc751c6bad31537562a6ecf5dbd71c1b5a71ae3e3eb06d635c7d75a706d79e35d61f3cc3eb]) (by decide+kernel)
def stopd6_78:=stops 32 [0x225b4da6629dc30c131d04cae704226cc611c35764b9c65d528d3b820e967510570d5d92f7193e821116ce65a893a882b84be94286629dc30c131d04cae704226cc611811ab5dc2ab106ce93ebbb23cc9464ea11ae12f9264fb]
set_option maxHeartbeats 0 in
theorem stopl6_78:stopL6 stopd6_78:=stopg6 (stoph 67 976 [0x552c07bb8b03dcc1c3dbc98a998399f343dad5c78a0d8505d581ece8fed14130a0d83d8d1c505d1c552d587141310e87afa3c715430a9f862a8e153f262a5e6ccfda280621d1543662a7e153b671431c6b8fcc500dcd1]) (by decide+kernel)
def stopd6_79:=stops 32 [0x325ee31040bc8a7d4a93eed3c7a7d26b37c212da7d26b37ed12da7dac1ae8229438f478d209978b4114a6f5633089bc608ccd19dd30334e78470d74f3d0becbe84ea065d0c304d3c265c2011c7a0804ca072d37b25d75a32ed044d6ef]
set_option maxHeartbeats 0 in
theorem stopl6_79:stopL6 stopd6_79:=stopg6 (stoph 53 989 [0x3e9d1f3c3e8c1f2e0f9f07cf83e5c1f2e4fc4555c2982a8ece2b30ce05ccc0b99d67ba285e37daeb154317e98e8a9f93155308aa7854ec26715530e7154f671]) (by decide+kernel)
def stopd6_80:=stops 32 [0x230fdb8104e4f9cf92eec8fb1378cbeb97102105a7716f8c813da09f433435d37bc99fa112c5774af1fc3e632fa95a3f84a89eafae043854f640622a8de76a75c21a6ba22a819a816e970be8413b0b13e5d3355bc794e27d1cb74b7a5587f08102e8fcf]
set_option maxHeartbeats 0 in
theorem stopl6_80:stopL6 stopd6_80:=stopg6 (stoph 24 1002 [0xc121a452091d441549010a9ee0d3f]) (by decide+kernel)
def stopd6_81:=stops 32 [0x34a088197433483368a67ae1ae843b3937564a081a318f9e591f616f191f427c1693e5b748413d84f82727cb6e90827dc8cf8d745a54104e44f4f9e481d392eec97b8c5f7e3571696e627a15edd482c2dd1dc815410edcd1f27dc64fb]
set_option maxHeartbeats 0 in
theorem stopl6_81:stopL6 stopd6_81:=stopg6 (stoph 57 1012 [0x478f156f0ab9855bd1c6df118c535c2acef7338ab58156313450df88ab585a46c80ab3892903f1054718e31dbf8e9c558c2ac60557c0aad8557c2ab601]) (by decide+kernel)
def stopd6_82:=stops 32 [0x1368f2a0a5c3153e935abe966bdab2afa306e937845655f5a1832207728083068de28d78669054f14e127c21a6570cd20cce295b847010e7c570cd20ace295bf2709ae10d32d8669056b14cedc35b087672649e610d32d8669066b14cedc2db09c8344ff3]
set_option maxHeartbeats 0 in
theorem stopl6_82:stopL6 stopd6_82:=stopg6 (stoph 43 1025 [0x815840bc205643de164561c2b06157f0abb855cc9c4ff8ab78ff8abda39ff7682b0e8e20ed15830bb6a2afe157b0d455ed5768c55dc2ad1]) (by decide+kernel)
def stopd6_83:=stops 17 [0x16d75c237725f16d15b4eef2e8f2abebfa8adafafea2da9f456d82da69ba9f0a136862a3719ba7d3353bca6c795021266efd]
set_option maxHeartbeats 0 in
theorem stopl6_83:stopL6 stopd6_83:=stopg6 (stoph 18 1378 [0xb49abd8d71f3dd76b75d8e39d6245c]) (by decide+kernel)
def stop_d_6:=((((((stopd6_0++stopd6_1)++(stopd6_2++(stopd6_3++stopd6_4)))++((stopd6_5++stopd6_6)++(stopd6_7++(stopd6_8++stopd6_9))))++(((stopd6_10++stopd6_11)++(stopd6_12++(stopd6_13++stopd6_14)))++((stopd6_15++(stopd6_16++stopd6_17))++(stopd6_18++(stopd6_19++stopd6_20)))))++((((stopd6_21++stopd6_22)++(stopd6_23++(stopd6_24++stopd6_25)))++((stopd6_26++stopd6_27)++(stopd6_28++(stopd6_29++stopd6_30))))++(((stopd6_31++stopd6_32)++(stopd6_33++(stopd6_34++stopd6_35)))++((stopd6_36++(stopd6_37++stopd6_38))++(stopd6_39++(stopd6_40++stopd6_41))))))++(((((stopd6_42++stopd6_43)++(stopd6_44++(stopd6_45++stopd6_46)))++((stopd6_47++stopd6_48)++(stopd6_49++(stopd6_50++stopd6_51))))++(((stopd6_52++stopd6_53)++(stopd6_54++(stopd6_55++stopd6_56)))++((stopd6_57++(stopd6_58++stopd6_59))++(stopd6_60++(stopd6_61++stopd6_62)))))++((((stopd6_63++stopd6_64)++(stopd6_65++(stopd6_66++stopd6_67)))++((stopd6_68++stopd6_69)++(stopd6_70++(stopd6_71++stopd6_72))))++(((stopd6_73++stopd6_74)++(stopd6_75++(stopd6_76++stopd6_77)))++((stopd6_78++(stopd6_79++stopd6_80))++(stopd6_81++(stopd6_82++stopd6_83)))))))
theorem stop_l_6:stopL6 stop_d_6:=(LA (LA (LA (LA (LA (LA stopl6_0 stopl6_1) (LA stopl6_2 (LA stopl6_3 stopl6_4))) (LA (LA stopl6_5 stopl6_6) (LA stopl6_7 (LA stopl6_8 stopl6_9)))) (LA (LA (LA stopl6_10 stopl6_11) (LA stopl6_12 (LA stopl6_13 stopl6_14))) (LA (LA stopl6_15 (LA stopl6_16 stopl6_17)) (LA stopl6_18 (LA stopl6_19 stopl6_20))))) (LA (LA (LA (LA stopl6_21 stopl6_22) (LA stopl6_23 (LA stopl6_24 stopl6_25))) (LA (LA stopl6_26 stopl6_27) (LA stopl6_28 (LA stopl6_29 stopl6_30)))) (LA (LA (LA stopl6_31 stopl6_32) (LA stopl6_33 (LA stopl6_34 stopl6_35))) (LA (LA stopl6_36 (LA stopl6_37 stopl6_38)) (LA stopl6_39 (LA stopl6_40 stopl6_41)))))) (LA (LA (LA (LA (LA stopl6_42 stopl6_43) (LA stopl6_44 (LA stopl6_45 stopl6_46))) (LA (LA stopl6_47 stopl6_48) (LA stopl6_49 (LA stopl6_50 stopl6_51)))) (LA (LA (LA stopl6_52 stopl6_53) (LA stopl6_54 (LA stopl6_55 stopl6_56))) (LA (LA stopl6_57 (LA stopl6_58 stopl6_59)) (LA stopl6_60 (LA stopl6_61 stopl6_62))))) (LA (LA (LA (LA stopl6_63 stopl6_64) (LA stopl6_65 (LA stopl6_66 stopl6_67))) (LA (LA stopl6_68 stopl6_69) (LA stopl6_70 (LA stopl6_71 stopl6_72)))) (LA (LA (LA stopl6_73 stopl6_74) (LA stopl6_75 (LA stopl6_76 stopl6_77))) (LA (LA stopl6_78 (LA stopl6_79 stopl6_80)) (LA stopl6_81 (LA stopl6_82 stopl6_83)))))))
def stop_x_6:=toC256 stop_d_6
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 188 0x3ffffffffff 0x40000000000 (ofL [0x40000000001,0x1000000,0x1000000000040,0x40000000,0x40000000001000,0x1000000000,0x40000,0x40000000001,0x1000000,0x1000000000040,0x40000000,0x40000000001000,0x1000000000,0x40000,0x40000000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffff]) stop_PM stop_QM stop_C16 stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nx:=stop_x_6) hs stop_cfg stop_l_6 rfl h
def stopd7_0:=stops 32 [0xacdf4335d502bad648cd0d6d08c57d2c142bf2ea11aeac6026fa19ae8c00be433cb208bd0e450af53e846bab1809be86ecd74d5d047d12f4bec86f2a1acc000be7b1647d08d74e32b37d0c006acfdd]
set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 380 191 [0xf786f0969053c2aac5b3de02ab16c288f705b3de0d344ff68c8fc4e4ba4fa335d3fd3fd0a597e8a12b2a4d46945f0b055657a63b510119b55ad886172d029d12dd017d091f89e855809448fd08ab19b65b8d3691e91e80d70b585b608c9fd0180fbc419b4046541043682307f99e0234fbb9c172a134b5f8d41122a34aae5ccc,0x2aa8d115b8db11511b59b2d0bcc31bcd07995268304a83fc505aca888fc2a782ac41185053eb01401f312a0a059882ad86d369a43a47a14ea785ac85548857a9c0f10f78b4da6e2f8943eb2c3de2f88cda336d375a7b50547bd6160c2688f7055df78236699e32a0c66f3dd5651095]) (by decide+kernel)
def stopd7_1:=stops 32 [0x8d75630137d0cd75330406eb75799439944c34fa11aeac6026fa18495ae9aea0fba260a7d4824aaea11aeac6026fa19aea660800dd4b2051ec4085a08ba162afa58681a65e421dd002ba70ffd]
set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 395 282 [0x7a23ea797365d19ce95886d56f344c744a7fa97a50b10e6b7a08c26cb41a6b61bea1ea4e8748105a6eaae839691ea4f45b8c1060eb86d1067a80e8ba0c7ed33cff46ad103f0411db8342d858318d0085ac0fc441c52028a52b04104f1014841570b589b0382803e620820c6675ca92d4f23f135a9c8f49f446b36bf39a1d0d41,0x6ab59a2109e233227a681c5b05a6d768aec8943975d7046d88dc2e0d7116fae0c1817116f6c4f042432d890f942392527f95407e02560a7a0ed830d13e9a247e27c6f344142564d48d2c12b010118349a08a1c2db1091f89e85583416b4693fc406b8ab011093fc4065b6d21d29d29d39d45d47d15753c3ea4432445bd4ebfac,20]) (by decide+kernel)
def stopd7_2:=stops 32 [0x9d53c841616baf3682ee5f430059a2c2591f4235d38c04db5331237d50d74b315051b1e0518bab0e4d1d0b9851b085d1d146851abe846bab1809be866ba9003752c814613681f9435f42c700fd]
set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 413 373 [0xbcb0f28dc0a05aa35226f0b4f1efe7bb9ba0961bf356a6befe58fc3d5a915890dc160e4ae68a8b7eb4313c1ae20b045e2ed7065b8d1e6f349f431d4f23f04e7538253a5621b55a243a282eb10119b59a0721d27d0af4a8b456d831b622130d81d1c6820ab699e346885c820c3883ae0c1a85588344447e153c1562020ab74fac,0x2d36e614debbbdbb6dc690e91e94a74a9c4f12e3f89d2bd02d538a0d2ed0e9eefebf2b109608142abef3e89e20a4fb997d3a8556209690a8e895808970db0d115cdb11a9f9e79cb6175a1528b65647337a361a9c0bac61458a508cb5a45257b614154b06baf0b49e8cf10774753c5ff46e6685ffac420111a90b0de09f5a352a,0x10b10a27934647e4b65a270a523f13c2c123f0426858d9acd04631269060ff33c50d6]) (by decide+kernel)
def stopd7_3:=stops 32 [0x7f577ebfd702a6faf1ff2ab137d6c182be401cba9b2a2ccfa11aebf3430dfb5d1d143675f4b2507ecba846ba09b6c860c6faa0035d7800b302948abd305150c050e557d23500f9]
set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 476 448 [0x1a53a519bd3d8e9110f51f42f30f4284a89b51a145078aa20c109a0bda5ba2456b8313091d68a048e5c873a237a7196fe78ab6a7a7b25ba6f4e2abb7ccf018214dae77f1083bf159ecdb6a41247a5ac5ff1888fca25822a8d22d9519344a0dbe2ab10bfe0294296c296d885f282aa8522517fd3c50c10702e094501442104b55,0xc3bd33d6124460e44654116d904192e82d5224ba20d08db1a29b698d106a2859e9110aad229678c631c09ae07c6a3fac4e2353c8fc45f661b4d07581342e5ad886bae1351ad85b365a02860ff142ac447e1449e0ab133c1401eb10502ac604d07da43a5fa10e86f39d3bd12f53c8fc5ff1127e8a7b516f4a2dd29c1046a34c37,0x141434837652105be91136ea9fed8484808a7fa1710a15fd127fa16e24609ed2bd23d3fd41d45d5dd55d0fb610e850614418854f46f66a74cd5448527446ee50a11e6318]) (by decide+kernel)
def stopd7_4:=stops 32 [0x28e838c04bf4294335d19541935d46450754bc9c62c6566026fa19aea662464a60864860c6faa1ae875b200060528fd541eed75d078b0e6d846ea5442edf5b0509f500a8e64ffd]
set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 393 571 [0xd2b2fa5cee7a5510460b95280b95447e2788d07fbfa8eb4e8215b9fcd31d0cf54f43eabad7b07adbb23a49ecee8ab460f61990852460790521bc2887ba51b99a17fc2b18b4a752f7389d050875fd2e790d2234359bc65ac5a1d574cf1db4e77377d2aa44608ccc821c6fba0cb48bee8830e277a7bae7a3aecff03e23fd067f8c,0xa7e623b52edcf47d0f3ba855f4ac0fb4ebfee793a20dbd928f3c3c9e9348fc56f4afdc94b125fd75dceff4631c7e4d468f37374874a5ba17ea41d20590cf4b3fdad4f455d69d4e7a585d2376cf55aed5fa9cdd0f843eb1e8207c87d10fa336c0e23439e208f7a1f16f6a20b484e46df479e459da8242326db9d417359d5fd091,0x22d28586a2a7882c0c090acaf1bb4b745fa0d77f04b15a30da6eb41f6e65d488a1b90425631b616326ab61b6d55d6cefe0a13c18283a78c142783050]) (by decide+kernel)
def stopd7_5:=stops 32 [0x5e53ebe74235d38c58cacc04df43044b5d39f2fa11ae9c6026fa19aea664a60860c6faa1ae875b2000604497d0e32cd75d086b1324b31d147b0bfcb33ebe74294235d4c7414700ed]
set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 410 469 [0x64f0ab722cde223f0ab3361b8557833299e2d96f85753a4dc855582a9c1546076703b19054f93cde15360a9767a7ad3c0a93117101f813b24e485479b02a2c150e0a831bf2704a0a7f278b24853d829dc14e60a6f571649414ce1385318296c14ae0291c14d60a1f050d8283c140609f736278814ce0b0298c8294c9f5852f84,0xe160e0b03057f8a15f626a53857b84f0ab30057782bac15e637a4e194abca7815de0aeb056d8205c0ede07fa0b9805458a854380817057382b8c6f4f989e15be0adb391215ae44a42b4c6f5366b02e542b3c0159602b1c233c025bc93c2b0c154e0abf05439050076b27ed4e93726fca27280a9f276c0a8f053f8a9eccc8157,0x6790cd4803bb93769f498937651094055d93827854980b566a54d90b2f056580b371bf3d3a7852182cac162e0b3303b984aab4a7852782cbc16560b27059182c7c16360b17058782c0c16260adb05638206c0b3d3d9a7d2624dd94424a156e02aac82a5c47e05538b0a9b56228aaaec840d899927a52b120161e0b0b1bd4a9ac,0xb9f2ac2e6c5b74f00b9705c982e3c17160acf11f02e0c16ee0b6b05b382e1c169e02b3c09ed91f8168e4e05c182d6c1596af0b43016fe0b7b219990b775605b9809d705b782dac6ff7a784f1abc2d9c16ae0b4f05b182d7cab959605ad82d5c16a60b4f0563857a4adb0b0b4b0168e0b4322b33215d78059f82c5c16760aeb05,0]) (by decide+kernel)
def stopd7_6:=stops 32 [0x182181a7d08d75630137d0cd7523043758079bcbc40ab5f44c55d1634fa118184fd808d75630137d0c61ae88ca064afab95d1bb4fa918217a981800fbc8968bc1f42303083b5d291456700fd]
set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 398 744 [0x791e8caf444e57a63a267a87a9baafa047a9fab3a32b4549a8ffc21d2c12b33d0112754f411a35da20198dac29d6c33d19eea3e814125d0111455a04f01428d4216b869510418b6dbed01ae14052a86602212a25b48f406080c068aab44e6820a78998c4b94d2a08208c10418ccc2a1b53c61b538873ae23685817040b8224f0,0x4313c1b6255ca877a0b60c28245ef4f5ee1501c690e890e8ca74bf4c7445d4f53d1189fa9c2dd4f47d428ac49a8dc68521d1294e9dea1e85d6208c86817111e9aea1e85a1176b1808087b5b06080d15108f4a76b83ae083b4046316eb508ab18c040514a569e2304119340416c5588173382e5428e6560b827fe2]) (by decide+kernel)
def stopd7_7:=stops 32 [0x296812a861e808d75f9a19ae8ce0de42fd05fd7d1af4046ba083adb68f5a2b7afa35aae90ca182a7d081ded755b506257d56b4ba1de19934235d38c04db432dd8111bc949a2b4afa15aae880a3000f5]
set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 464 201 [0x19de13c36bc14364c1ad616606660d57568374d59171b4d88367c1b1e10172a06e78372cd81b56035fc55b0371c06e1aad81b7e00dbb054144f6c420db7150db33606d78b5c406d58369c050adb04bd8295822a86d1902ac367c06cd906cb8106c98a1b1e0362c06c38360c01afe0ceb140ad7012ee04561af6101aee0d73544,0x15014422a015ce0261c588389c1c46041c4b81c3e0e1b1615c60a5f7a784c18109e1bfe0e170709837cc1c1e0382c1c0e1389e01c060cc0dff01be60def006fdab81beecc0df3058837bc1bd60de76750376c1baeac373c270cf301b8e4f0de306ef80da301b360d6f36019b8356caa06ed80b81b660365c0abfac0dd714372c,0x2cc03a2d587398398c548f81d0e0e836622b6213c396cd95039fc1cf62b0e7707398397c839bc2a8073580399c8a55587319b13db0b5872f8a872d80391c072b84e9072193c38bc1ca60e4f072580389c070f9540e470213c38ad981c46ac386c58721838bc50e3f140a5a96071d8098301c6e2b5c45951513c0e33071780e2b,0xfff7fe1da60ecf150ecb01d8e0ec301d7e0ebb083adc083acc5415d60a0ef6332d7d740b5875783aac54ac3a1c270e7f073d80e6727872f83a9c1d460e9f1503a6c1d2eac3a0c1d260e7711f6c2c3a3c]) (by decide+kernel)
def stopd7_8:=stops 32 [0x675010611ae989a3f684ba012fd0830cc046ba71959be866ba99891821be8418c6f217abe845a3fae6008e000b141650fa718b1959809899891929821aec460c5000fd9]
set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 515 479 [0x96914a21156c0f232cf30f1b084077580ad950ed3076193be078f8cc903c6c83bfcd883c5c0be1de60ecf06d7845443c4c078780b9a21258077380ebf36078588b884077191500ebb0202e2cc416e01e0e0f0301dfe00edf2101d6e456b81df600ef720ef306d58a81dde0eeb01dce0ee3083b7c83abc80b815de098b099b654,0xc39007cc3e0c540f7f202943dec90186e0f770aa015e60263c08cc03dcc01ede03dac45c0f6701ec60f5f150f5b01eae0f53050f4f117101711d525f70f4b1987a3bdeaa1e860f3f1d52103e078b19bb928befef0b5aa879d80f370799b30f2f05b6540f2707779ffc3b1c1b6649fa7ddf4cb9332ad81e5603c9c1deebff4884,0xf6c6fa877583f5cef87618387af83ccc1fa60fcf07db83e8c1d060a05f78a1f260b0cc0f83203dec80e490f5b079f83cbc2a87e583b9c1d7e107ab8a87e3803f0c1f7e4f0ee305f383aec01ea603eec1f6e0edf082f8c83adc1f665500faf07a7803eac2787d38cc3e8c1f3e02e540f9b07cb83e4cda107c78122e601f165587,0x60b040bc81562056102707d380408c084201e6c401ffe0101f066020362eb100b080b83fdc020262a58807908058401c20060fff1587fd83fdc1f460ff307f780fe707edb30fcb07df84f0feb074380bf3148f81f364e07c380f7f07b780e390f6707a183cec2a87f383f4c1ddeafd3e1d8e0f970741ec60f3707f182a07ef83,0x11f427820360fff07d58a881984e205e1023081b83fdc278206]) (by decide+kernel)
def stopd7_9:=stops 32 [0xf4a6a5f4a25d04db4334d98c4821ba842a072805e455434d13e84606a8d74a5515c53e846bab1809be8688c1535749753e846ba71be866ba99821bec490de436d5d0bb421b200746fd]
set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 517 1038 [0xdd3024a26f76d654b0464ba231245660856d630509516809585aa8d701a66ad4f6cd465043a9c0b7431d551168969a9f4f41d188d7695b34e92eb42f9a39b6829d551b3418851a84ac3413c5b0db0d1a75548fa14556a12a40510509ed9c8a329332ba2480a78a40850881145d20acf3f905b1020a82030a279bfdc2cb596bef,0x3dad97df1042fba70e90eb60d1d956e59b91f2927d02ef19c6a4060eb8da104388514267c41979b45da020216209450144262a47864b551010b104a280a204dd2cf7f8921a4107951e418cb6c18317e91d592d0a7bad21589c36a78cf7c435a0bae25ef817040b8224f6c166a78cc092a47ca6a73b761b58a4f7bd169b4dc5fe,0x114015c916f29bcaeb250406cc20b02852a0293c115a09cd29614d751742a35d59f145cfe59cb654120d9c1a72f918316a6c28a7748096caabe25d2b64b5b2409258853c10b6825123d33d4519b97f2a64f74cd29959e51f4b57d1df739248a18c60ed]) (by decide+kernel)
def stopd7_10:=stops 32 [0x24d797549490235d2634026fa196ea44cdd5e2418167d08d75630137d0cd752586ea33e9f4235d38c04db5f9a1a535d26143e3457341b343074fa11aea4d0dd423d08457d2a14041000fdd]
set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 481 324 [0xf5867c491c24866c123f091d80b0b14123727a2a2b6ed8243e048cc9090d93c480c245e122b0913938091180487c024260121b090181217162426121309078482c0240e12796090182c289e23b611ff08fd8470c23ee11bb08c3847cc22de114f08f7847ac7be023ce0eb7089d84225e550d0b06098112708446c9c43ec0b6e1,0x892784a8c253e129b094b9270a891f805a7144a4cd96e56094797f825165ffe14289e1b85e62476ac4a1c2506127f7ffa02e093b812733bf6ccc2c3c826bc8d995024499cd8249647be8a585bd7049bc8b02e5645c56e024d60499c8ad1dd25b809319074f120e24beadb0496cd824ae0b094213c456dc0e09298493c2496450,0xa184c0cd825e60187c097f8bd3c4bacd825f604bdc25e612eb089f84f069f152f90bac9fe11a62a25de11f9225d6ae097384b8c258e13c12df06be095993825b604b3c258e2896bab11625a603896784b2c258e12bb0504abc545a2b12c30257eae095d84adc9f5c12b32ac4abc5b72c04a4c251612ab7ff89539014cc126b27,0x1e1337097f9b04afc6e09118454c513c3f0cd9557d06898307c27a09b323f2401a8c0c5605630812ff09e20fc90627153899584ccc260e35f0487c229e4540fbf099783aec1a1e0c1b09e25ee0188c0abe132b0098f9b1084c3c8cfb6575899393c4c6c1c4c1c228e01323052c4c7c26361317098984c3cab130b0983812bb08,0x4d1c84f04d0c267e1157028fe144c9c84cec26]) (by decide+kernel)
def stopd7_11:=stops 32 [0x420cc744182cec0b96053b05054186858ea7304a54182b5808d75630137d0c99ae93280470013c019131f1a1234c8fa11ae826fa19aea698dd439d5d7ed0cb5f46156d14d00f9]
set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 533 1234 [0x9ed0142e56208355c4694881487e98c87913dd4820b60c7da4d6521a1ca055809ed11d2c85ed9d2cd704106aba035c53d407e028d4f22e5b23feb7da12ea727d2bd09a8d23646596a2ccca741186d2264388529a545a2db58f1bed13c4b71026afe8847d074f156890520943a7d6240c8082ac4a151627ee807042c12874fcc4,0x8ca82d825ae211595be4afecc9b352482f99a03ff091fa823458486e544a569912a9f9905f3781fd8647f3414b52c0b851095ae6608d155214a1b12518281482973406f64aa0bb413c66eca1b22a7c801fb909ed64df5f66a7d7d4f0abb7da47a4ba8b7405ad0d27d141c5a6d0a2ab2db1da4ba08c37d6cec64a179fa5628da6,0x814b9da6ce9d0a7889011701527edb8d37c60f6cf7d748a9276436a4a31a1129d48304abdb27fe4c3337cd5b284e0e3fe9e7c39f527e79040301c3b318c4f86f99d36d25d10dc477e3cd6ef29e3f104b156086449580c4083884662e90b215a191f0e8bae08c0fe0caebbffa56071022cf464389792d8867bf580c17c43321b5,0x40d48460353e247b5bbe0efca1937a46d83ab2f2e1caeeb5e]) (by decide+kernel)
def stopd7_12:=stops 32 [0xa0ab1be861a2b046ba43abe98da089af26229f4235dacdb482dd04b1b6bc7fa8244df5e027d5d120400f8e02478080203e34d82cc133e9c69ab1aebf3410663a1460c0037cfdd]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 702 1349 [0x2d24ba93c251c9496531955e56296ca5e1983663298f666b9a0668c9a366cd9b926e59d724a01fef267e59fda414cc08b6040701c580bfcef49d4bd0a9f118c7511a1af062d26bb4bf4c74a52a24e4941d49d57d5bd68a5ce965d73d7dd81da066d99d367929af00ff5609f77dda14154b046714ae424067cefb63bd22e602ab,0x14295ce6a76bf5fb9bdd452334e4db737a49403822f85f03033bc77c5b1166b79ad85b63bc37d22e6087aab29ce9de88fa93a0efd5d20a4a092ce4d4918c6efb0ba97cabd35c9dd7d6617991e4a2e6969b566ee90119bc51602c6f3e7eb9ff2414dc0816038f66095acd6c7785886e23bfcc4c3ac7a216b2c63b5de5d24e4a39,0x93925cc99b284a7cafb226f6636999e576f3d4cde7286df33c631e6331d33cb7e27510918f323f8c9ac087d8d195db7db09a7279b9b9672d90cff924172c0b0e053f020780e4d99652c7e208483327db7dff47c44c354797582010f9077facaf410087c3ede1a4efe212df46a0b2d88799ad2d036fa1e0646b4f9fea3eb5e997,0xd25d2fd1cfaf9cddcfd5bd61d0acb4fae16214731ac5007add741aee81c073447f5326fa21e8146b4a273fed5bd0527939a6ba51acb10a9911b91424aba99f5b119f7264ada6c29bfe71a9106b9988d3744824a67c42ab736ce7e4974bf4e74ff6b11058852740a093464bc07f5905430a3e94b2f148d48d7ad2fd14255fa424,0x1c119c060e046fbbe09c5a04d11b4a8da48bf328db67ca7978c358b8adc10b047696577e9e1c2d7de9f9849620f505da581619de941c4f02e24154154b45089dde93d0194d65109c6eb49f4bf4df4ce1298ba4156ca9c4a4bede7f8943d53d5fd67d69d51f8893c62368d34af4566037e7624b149d5fd053c5ec6e8954be5db2,0x90957feb13ddf969645c2856d6404a89559f29f99c960]) (by decide+kernel)
def stopd7_13:=stops 32 [0x4cb0348117f048185e51bc208ab1d3a6066b08302dd815ecb8c13750416f63aa0c0f9604aa821c6040aba4d283a69f4235d38b1b6bab4d74c75631d088ac536002b2b0ffd]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 621 1432 [0x9e0516f727283437c7784e4a39245bcc2dde138b3ca6cac9b33ecaafa53f21905ff1383258173c0b26054f020980e7d9880f4f0df116eb0b69b317fc5add58b758ac05b9c0d2850a92797d705b8c2dbe054b0b6d85b5c2da62f1558b6785b2c0da7d02973a129e9ca168067c2d8e02855542d8640b5fb38fcc5aecbfe052e1ac,0xae5480a193e9e2e2e17131ed2b9cb4322e1e7a66249aea70593ed907791f042dfe2a02df649d27dde2e164091ef256c4ba4b45202e0e2a2e064577366ce1139049601c11bc061616ff33e97c170382df62c0b2ce84d793a64db9403fcabae241542733af642c77c778216e715016cf24f49d1911602deedfe8b5f8b658168b16,0xc2ef66cd7c17772705dcc2ede17531505dac9c170f0b55826e4cf90a90c8b2cc31324496cc90069dd6499940e9c47c5d9c1517630bafb3175b0bab859a45d4d0ccc9328b66480d3803a347c40ba79380ba5862e555163f54e2e8e17430b9f9a09172b40b20b9d85cdd98b9985cbc02e5640b939382e4605c7c2e3645b8247066,0xbef85f6c0beb85f4c5ad7137fcdab263a2f9e4dd8fc5f2c2f8e17a30bc385d6c2e6628be1939eb31fc5e1c2f7e05eec2f6e28bd9aa51c95722f5e016b0bd585e9c4cc8bd191f96c8fe2f3e179b02f2e4e28fe91e729c5e4c2f1e178b135271c8bc3b5f17870bbd90e94825b2a2eae172f48f33e489e1bb20ca605970bc185df,0xefbdd18170c09833a8301e289eb05c4c2d2e180b16f745fdc2f9617ab0bc785e0c2ee61743675b4dfb365c80878df04eef17f71e72300e6ca8b679278ef81be2d2617ff0c01936545d7c2e6eade6fe91382d360bdd17f7562ffe13e2ff64e6f8bfb85f1c2f4e178b0bbf8f1947a4f5917f30bf785fac2fce17e302ede173f66,0x1d85652471323d67209b666d96e303e8e569283827c602c7848bb185ced5acdf92d8ef0430362a02df649c5c5cd82ce62624b3933a4e2912c92c6cc8d33c495ccd9738048087840cae05d302cf8155c083603b306fa4e]) (by decide+kernel)
def stopd7_14:=stops 32 [0x2e41bb4f7318918152c7ccd0c10bccc05eb05ad3d845b331f33031b1f3c9a4088b1012065f742085d46784f2f3a5fc41cd35f4cf44cd089fc72fa292127f050041cf9acd204291451f7f]
set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 298 1544 [0x2772d73822efb8b7f041269b0f7476d48b9ec1420148a54ef4f7afe0a59c63102014ea98ebbfbd7102813db62f623b69badcb240b8b2d90508409ec46d42546fb86a76dcae446207d88235b1da3c965b19a1ec11a37239409ec406b83299fa057b882963922eed98e4836a63b35c59878b6bf1e902e54cb882f32b8fc83416c,0x205307d99d53413be873a8495ae22a24d661e37f2fd6c1ae0fb110dff4192bd6cad7135ed36544fe22b6abe95e83ec11827b19519b7389145dc6884d4d17738dfc1821b5]) (by decide+kernel)
def stopd7_15:=stops 32 [0x7981a408bf821bb5bd5d407a8fe193313b8c2ace29ab9d220430a4881524192f90652610232bbaed095c8450104307a5777d7285dc1303186ce2327bbeb885c9dfa17508c04c0c61bdae18db]
set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 287 1575 [0x60654c325e44718d7032aec9e42bd01953366512329e0652c7b194723d83286193f0c69864ec2064dc3266064bc23db60c678ca6433990f60c958649c3186caa463fc324618ef3665725ba3226ce323e5ec13191b17e8c7db3a631ae4aa322e32c931d40c898f6321e0642d5c18eb0c6984317e40c838a8c55818a7243206177,0x3f285c18f70267b0666c0c79b20915463bd90c80ccd8c8a4cb898504d95f61515130f62042409fc18eb0900c73bd8330619970cad864dc33262b91c8c9589f5b3249198f22a07cbfd8cc5865fc31be198703306f60cbd8636c64b2195497832fe197b032ee195b0cb98651c3266196f0cb58659def26919270cb18a74657c32b,0xbec51c0669d8ec95ae67051eb8f4897065bc0b38f0414598cd1a3a0667cec0b8833e]) (by decide+kernel)
def stopd7_16:=stops 32 [0x42929fdd0e5fa08336f14840c238189053fb631397d8611942d50776011012060c947a300c90f347a105755ff3064a77588091e7d03cd03d55fbcae9a408afac404bf865cdf]
set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 343 751 [0xb881a0b26c19db1ec121a07219f77b194300d018643c33ce019ff0819fb7b19f70327e6c190b0cd7867cc33c6067bc0cf58679c33c6193b0c8180b8819df26c19db1ec0675c866ccd9ec674c326e18ff081866288ce78f633961da2a0cdd8671c866cc819c311c64cc0617866fc2866ec336ef63366064bcd831f619af0cd584,0x8619af026c0c53030b60692c15019ab474c655c06278615c8691c5195314690c0625851c68fceca058e0ca79d862384b8329641433068ed1fda2a18862380d1b90d199b4345ef71d30c3f05f628e7b1a23018766cae380d1590d13bd8344600c3757067bc81a1f020686c7b6cf60cff8685c867dc328e4c644c34261a0f0cf5a,0x659c21a670eedc61ac17e346e2df1a130cdf810c8d869cc18d61a6f11e30de1a6b16f58d078b0699c219635b91e30d6ad633760695d1d30693c18ce2c619c348e1a3327c66dc32be0c63578c318698c345e456b19b30d2f828cad8a54ffc696c478c2f8695c08b70c5b20694cec68bc09862b9b0693c34]) (by decide+kernel)
def stopd7_17:=stops 32 [0x93f0c7f855884eeb1012fe204c57712f0348117f0481858d6f3bd09a63f8e3f44fc52fef526f7a71f55e4627b04aee9bf71847a51fc424fb30e91a19740f32ff702377b46113447f1a33ecc3841497f]
set_option maxHeartbeats 0 in
theorem stopl7_17:stopL7 stopd7_17:=stopg7 (stoph 268 1693 [0x1775b66fd20adcbf1661fbfc956c4c76d95109717b817336c4e3f6b57dcf042fb4247ffe850a4710bd82aea3387bae10127b95abeefd31e40c891c1df6bf77e92fb1470dfe57b0f681b5e024b557d078099fe2be95acea5c0ca720257b4b3a16fc14a0c751ec0b9520645bd83dcf20a6b5dd0e124144ed7ef0720a5bd2dc8291,0x6d051aedda9f192328323bb1369c448c07d8f0b3c348853b126a40a8fc248a13d87072211471f03230a11c775c51ce0244b8b318f1ae56d9bfc82456ccc18e08]) (by decide+kernel)
def stopd7_18:=stops 32 [0x144ee0942033670e55cfa27534c08dec1406d6c0f2737bf34bfbdf845fdefd62fef7e09031fef02a577686949e097a34642877abfa43dde405edc7818ebe96c8fe156113f7ab7f]
set_option maxHeartbeats 0 in
theorem stopl7_18:stopL7 stopd7_18:=stopg7 (stoph 279 814 [0x6c3cd88d1aaf00dbb846c2c0db99b2b1b6f19c6c1d1d301b030db586d9cdfc6d8c0235fe1b5f0dad86d5c36a604c6d3c235f61b4b0368e1b430d9f806ced5c421b370d99811b2f0d9581b27093b8d9186c7c36361b170d7f86c4c86c3c51b0b0d8390d8186bfc035f61dc6bdc235e6b7bb051c6b4c20ec6bbc35ae1acf0a1733,0xe1bf8376e6fe36966c1bb70de186e4c377e1b7b0db186eec36b611b1f0376e1b6300dc386ddc2368e04c46c6c37661b970dd186e8cdfc6d0c37361baf0dc986e8cd836de4c6d5c237561ba70d8b86e8c251d31b530dcf86cfc37361b970dc9931b8324371e1b8b47046cec05c1b135706e1c37064355e14736836fe1b7b0d578,0x1c17038266fe0e0581026abedfc703c38161c070df98700c37de11be30dff81acb7b1ab30dfd86fdc37e66c101ac7233837de2a37d606f9c37c61f636be1bdf00ded9151bcf08dad8131bcb08deb86d5c36a61bd31ec1bcf0de5846d3c036be1b230ddb86f1c372]) (by decide+kernel)
def stopd7_19:=stops 32 [0x1a3232fe10d35f749fee045eed8f505f6104bd1a243088b4791a309588709fc12c5def011e1c7df5a11d1fe08336f1481be909081e468914327fa484811834c082183d2bb943cd7]
set_option maxHeartbeats 0 in
theorem stopl7_19:stopL7 stopd7_19:=stopg7 (stoph 244 1798 [0x9dbdad9f41d885bb0eb3e987a5f9b7b5f4e858f9d2838c799e8748fabfb83a171c5a6aea116827e6c8ec33d4d1f44a99e6cb0edfe8c76698ef9b3c3b5e32e8afea43b12aa8bb2dd372be5c8a5bdb9d13c715bd762088b70f224133c996fe815f3ca91af41f2a5af61b527d4dfc4f70d1f6895f2248f6bf443c8905bf8abe26d1,0x55bd41738dfc4105bf8cfaefcc961dcbd29523882df325877af48f4a77cd985d1bf04551f3257f7a74e7d79de9df364440a392ef9b21e74a37aaf3e5875deced62d00fe849b3a0834d758770f7674b9e23d0]) (by decide+kernel)
def stopd7_20:=stops 32 [0x94c0d204458809032770500404f99cd2045dce2ceb1777e7048190dbd05ed7752747d7fcbbc441881cab98c3aea117f04c16f17b3fbdffc3fb018bd8c387d04c201f33ee3cff]
set_option maxHeartbeats 0 in
theorem stopl7_20:stopL7 stopd7_20:=stopg7 (stoph 349 1828 [0x4aa7b44d768886822befe5925d102e5468bfd895968850684288f685b2a7bb21f04979ec1fb9254a254399ec5212a8df705b2a5fec63f564668bb41157ddf5a49684d66891713f616fbbeb48c357b4ad04fd69145fec44d1a27b06876510a05ca9e8c87a525fec1409b126549a7b9ed0c4c7ce962e6663a6ebba2567d7667c71,0x5b2a0d40d14701a84147fbe6b95d7330406383ccfb240b8b38f004ed5c2831c45403e05f62d26828e11e8a27d29dbddfae6a04be37daffd895efd72009d83d9425faca009d845738814bd92d29bed11810eb612ee76ba57a7d12202762dd22e0d733063a07dd605cf966b5c5f3482810]) (by decide+kernel)
def stopd7_21:=stops 32 [0x135c223f9a60438a1a6046de89849b387eb0ce6036b0971de09ed1cbe8a4849fcd30237b0511838c043175c008b4e66902149a1d09fdeb4ee9aa7f3df3b8d38fa095ed071011de15b117b2397f]
set_option maxHeartbeats 0 in
theorem stopl7_21:stopL7 stopd7_21:=stopg7 (stoph 238 873 [0xc7c71d570e938374c8a8972a843aa6f7ec75fc56a39ee0dcf2603ade1d8e798372c3af63385953ae0e778115fa7e671dc5f6c1d7726d881ceb7b1de61e0ebb8adb854371c3ae6a80eb99b0370d576d957606ddaa1540ab40add22beed99b656876035f91c4fc131d6f363b0759c5cc6b8f1d6f0edb06b83ad6aa8e0d509712f7,0xa86efabff69fa775d7e3a8e0ddb7baff38ee380ea18375d5c2e71e0ec59352e0e9b81663b0e8f559698173302e0e9b9050cc1d83470761c1475ec37ae0bf1d830e998730d9c79970757c3a5659]) (by decide+kernel)
def stopd7_22:=stops 32 [0xbe8fe35a0937845fc110caded2bea7f081de68fafb461a410c2d3fbc081df40fbda6d81a4083128a5a3f8c4a95a343b6312bbb831243ebe9858fe312814c841de18f86db98536dbca5e037b7af2ff00d2df089b2ff]
set_option maxHeartbeats 0 in
theorem stopl7_22:stopL7 stopd7_22:=stopg7 (stoph 199 1884 [0x80b9ed4a0f59fdb97667ee487b1daf03b6e076cd9fdd91dab03b6e6cf7e56605c1d9f67ae7b076cc3b26f7a508ab31d9b671daf21dab1170b5c2850769c1efc8ed183c49dc10ecf843b360cc6d367c120ecbb39970764c7c320799ebff8a4a99cafc72875fd97a20a4b7de71fed671d8f3bf71ebf1dfb1d8f2abbaa37dfc9235,0x776c51dd7140a51dd37a3354e3b9e1d824d7a52179824cf4e44b89fa923b961b55c1dc7670f63b863d79333d891db703b7ecfecc8edd]) (by decide+kernel)
def stopd7_23:=stops 32 [0xbf14f44df1fc22022fc5fc327f348186bd5f1b11fc6bd0f04627b6db83acd1f6f695fc7f9a6be1f21d6bec20bea343fe111fcd30236f44c24b9c3ac736d7b1049bcd2041eb468c9487ac5f513747f1ad34df]
set_option maxHeartbeats 0 in
theorem stopl7_23:stopL7 stopd7_23:=stopg7 (stoph 190 1911 [0x251c77f54824516631e24fbb8e3f4c93446d64d101ae078a1157e690731dd73e692b25c128b33d87a347614a14b5cf568ad06d7e6976ab4daedafcf20d28b4a05287d1354e3f44bb6bf779fe991124ff9dbb603447bcc0f04285fb3730f2db1661e4da836bf448949a50a5ae7d49a136bf44bb2814bf54d53a1688d05a28b5cf,0x1501940b51dfd32]) (by decide+kernel)
def stopd7_24:=stops 32 [0x3f57b1c9f453212ef0d39b58a484bfce41a6046f61aac0c31b5b608b6665e7c1b3797b3189edefcd2fef7e117f7bf58bfbdf825fc3551fbc305fa345328362417e17aff]
set_option maxHeartbeats 0 in
theorem stopl7_24:stopL7 stopd7_24:=stopg7 (stoph 183 923 [0x8e16710a89f1e430aa3c7e01e033be23c1640f1d83380efb93b42ec78dcd9991705b33d72ddb3328f198437fab624d1eea07b60f19b7692bf8ef9b3f7762cfdc786c0f17a383c5e1dff03c5e238f0f841e2f0f1181ae3a456c598f15a3d088e3c2e1e273628e8cb2440b1db32b9a88f1190efd8550787c3bf60786c3bf606395,0x1e1756676c43c561e2703c1e2fc59c78a554f9511e4b0ef8083c]) (by decide+kernel)
def stopd7_25:=stops 32 [0x3e6b6206283e7b388b12b20214b42db0f6e7f7de7860712b226448820255080cfe3327713b1f46187af69c21ed47f58318bda988fad842781a3ef6d2c097fe0696f841b1468804227f1a3e0fb]
set_option maxHeartbeats 0 in
theorem stopl7_25:stopL7 stopd7_25:=stopg7 (stoph 232 935 [0x8a22c71d83cd64c4799caa16a3d064c4798c023cbe1e7f0f3d804796c3cee40f39954041e6f0f2b879ac0252a2d624078541e670f319140797c3cb6338f2b8a57dc0443b6cf723a1544cb9ec7702e21021e531ee03ca612e21db607b60f0387621541dff03c5e763bfe1e4f0eff81e2308f27902a8f1b86fc40793c221dd40f,0x3d464c0b8877342901e9f263d36154107a5c23d164aa23d062d4738f49857c47a3c58e5407a2d9d0aa2368afd84be6eeebee0f43876]) (by decide+kernel)
def stopd7_26:=stops 32 [0x5ea2c3afafea116bebfae66c815f1cbebde9fdeecfaf723f825855bd4cc3b9c58c5604dbdc2be49771cbefc57c27d7da497df266ae3d29a97f2897c4026dfd13eac60288c1c65662662418a0ffb]
set_option maxHeartbeats 0 in
theorem stopl7_26:stopL7 stopd7_26:=stopg7 (stoph 258 952 [0x2d9c3c6c3d861ebb0f4982880f1307e6257fd8078bb3b71eb703d1e2fd0741e26cc3c7abc0f3f806abe3d563d83cf605b07a9caf8edb07a8c45c4d0d7155355c55143d8e1e9f1ec1e772602d57c7b1c3d8633a623d7e43d7e1e971ec1e6f26020bb1eb30f5d921d6f5411eb727eec6a0f598b57623d46047abd51eab03d4e6c1,0xf75877122acfdc4b8833f7405ce51e33207b9c3dbe2dd0c458afb83dc61edf05188b0ee256e9b3dc40b307b5c0f6d922bee57f4ee0f6b81ed30abee85ccdb2b40b340bbe943ba28b312abb02e544b83d9e59c783d9e02e543c9c9f8f6587b]) (by decide+kernel)
def stopd7_27:=stops 32 [0x44388b12b20240d540c899262244b081528f925268410951b20f18058a29ca29ba1e3a29aa0e32b31332631232c33430437d08318d8ff9]
set_option maxHeartbeats 0 in
theorem stopl7_27:stopL7 stopd7_27:=stopg7 (stoph 359 1979 [0x171035fd03ee57f12a31814776c6687a783dc65b9970a30666252bef510f4036e287b834ccda2f7d7f2a0f167115ae0897117dc770f1287dbbb85cc480f107dc7705b042dcf71dc4adca7b8ee27f6db74157777a8dbe34aaa213b8cf48053bda5ce3577afecf498daa5ed4ee33f25431dea3517719c9115b9ee351338ddc5ef5,0xb5fdb3380be50f6754e77dddcafead2fd0f6307bb9c12a6c77f7afe1731203f312bf8eed9ee257a1ebe2bf88874400a7085cc2c3ccb8b3f71cc1afed96eb5a1501eb6a87d7f4692e87ab837d143b857f4206dc12887742f70a257f3dc3da1ea62bf895ba29d4ef05c12835fc2dd03ef5c56f5ff34078]) (by decide+kernel)
def stopd7_28:=stops 32 [0x418c0bd3e7b348111620240c9dc20c63730bd43c626624181167c1a4088b101206423f5dc266423f1fe625847c80c96ee10631b985ea2632c0c56608b477d12181768436313db634fd]
set_option maxHeartbeats 0 in
theorem stopl7_28:stopL7 stopd7_28:=stopg7 (stoph 234 2025 [0x738704d305bf8661f0601d72dc2ad88a85cd067b72a2e3a39eaa8951cf40ab3a5503e05f60b3952d121efea81399b33ae2498660e740fbcdb03ded54b2c822fb59a40f77540b81edef665c0f6b1170411512e22852ff6d9ec1bf418172a05cccadba672bec1bf50901711505d9516c5ed57dd0876d9513dc2b5fc59c295403de,0xa79c454adfc59db0adfc0b9c2a1f0eae676e05c266730]) (by decide+kernel)
def stopd7_29:=stops 32 [0x106a6a5fdf7ca27f04a101861f6f682457fe8be8ceaf6fd612e80830ca1878a8e0c1334f6115f389597f0cafa64488203fd069022fe7101206aa060bd5bc9e429d87f1817a70fef]
set_option maxHeartbeats 0 in
theorem stopl7_29:stopL7 stopd7_29:=stopg7 (stoph 305 1978 [0x1fcf1b83f66421455ce3be6404e04efe1902eb54805c3fc65f149011954807c54201b7c72402e201310018122fc921f53e59200f040163e6920071001810fffaa3ff60f9e47faca38876a3fa92877fd591fe70ff188e3fee1ff3210ab00f12e663fde49fad258f2c7a8ff587f9c1455a0a5f5e6a04fe1fe322bbad203d311d95,0xec817c9902787d5c26c5490018205b07a523ea6205f102d80a14cf58d9f4e42057147fec267b1f4f102998e94cf62d950690278299eb1d20fff8a8fa99efd391f4f0bb6cce1e9c951db62ae10258811c8cc7f4c0fdb92f5245dc4b840865987e7203b5480fdea481706b8ec080ed5c47a92880dc1019880bc1015849dc07f7c8,0x1899a839d31f6310318290399899081bc5e40d64cf640ce1f5f094c750c4c900391747fec5f53d19f5247d6c40c62acf]) (by decide+kernel)
def stopd7_30:=stops 32 [0x3a0830d38f807c8467b34c08719f840a061a7fac1061f3f6891d7f44848f718397d7c10fe18e2ef18290a243f9a6044ccffe2fe13ebe865a0c2adf493fa408c7ef932f71836a8f7e3fbdf847afe422313f20d7f]
set_option maxHeartbeats 0 in
theorem stopl7_30:stopL7 stopd7_30:=stopg7 (stoph 242 1986 [0xe0201327c7fbc3fae1fbf7a323f16afae54769104390170a8203f5717f9a879e94867a552f5b3d391f870535d0803c007e4dd2de3f8e3dfa723b91707eecd83f06ce0818796c43b07dfc26bb561e4802c7a723ef66224f524df42f1f770178fb98a841066c2f04eb5c207f360fd78207b0a1faf15081dc3ed610c4c821d8285c,0x1041364412ef2675f42093548fe549047aa404ef2e4afcafcf32445202327c7fdc80b54fcd91fa32a900f8806cefa4fce91f9f1e7ca33df424208b2201b0ed3011d89707e5d9eb8915b3307e4d9d05f8bf4a07f6c1c1fc31730b0f2b6caa7e402e4f8ff18821c9fa123f1]) (by decide+kernel)
def stopd7_31:=stops 32 [0x5d865bcf340fa8ff29041de177113d8421b45431fc86df2eed193c84fa106e93f989904424d5bd505040d670812ebf8818ee33a091c044968707fba0830438f9f425d01060831f6f703124a12680a208320ff]
set_option maxHeartbeats 0 in
theorem stopl7_31:stopL7 stopd7_31:=stopg7 (stoph 291 2087 [0xc701aec40bc1446b5dd705a20a19c21d8e20566c49d0f609d1228fa204e12e28e034408c7b04e6976a3e880f902d2691c101b1b4868080b90285aed26ad1d839f588809b304b33e517e1e31013171c6de5f106d775c10ce2b6388078106c715a20164c4401c58f5af0400c2652d7d5b1083387ff8af10ffb672a9e38a2a1fee1,0x2d69d8934cd0105b563c26bb4a142d68296a0526af4151b42a21a020aeac7b666d96e231b627eca882985d8830413c541a0208e05a0852ad820862f4543b4150f60cde88218a833f44de81f4f1c40dc156c76206649c0a502]) (by decide+kernel)
def stopd7_32:=stops 32 [0x27187f08719f840afe89092ee3a42faf8a1fc31c6de2a4217087f08999ffc5fc27d3ebe4cddc6d6423e18fef7e11f211a3c95fdf7ca27f1019b7f490be96f87f0d1241f3d9c44c820ff0db889ec21fe1761aaef]
set_option maxHeartbeats 0 in
theorem stopl7_32:stopL7 stopd7_32:=stopg7 (stoph 204 1047 [0xd211b5704845c803e10a19b132a109f8beb842761faf00fd7884dc03f5607eacd8884cc10978bc210702601f128b4844c7b210f17d4840cd8982424e083ec4256ae204842c5083cc09807c28421e21270261ec61091883bc41cea901dabf04847c419e04846c422e0211308843c41f64544210b3b020e7095109b238b655b2b,0x14b57758209504847c419e4f8173312e2cc03d17e17341c0f6caa7e2ec82bc254828d5e57442560a81a8788]) (by decide+kernel)
def stopd7_33:=stops 32 [0xa869afa74a273844fe397d1490aa20d204295454709ca1b91d2fef02506f7691c2fef0107eb7b74397e820cdbc52104fe182b621f7b68544327f08afac4042a68348117f044baef]
set_option maxHeartbeats 0 in
theorem stopl7_33:stopL7 stopd7_33:=stopg7 (stoph 177 1065 [0x6021b83afe290bb8b1cae78952390b984437e10b78551215354a82429e208b563d76214b5600d2b5caa642c6238ecbf1eb719c21475642d61442ce0b8fb71d7b10b190472d0eb7848e42b610aa01215f365404855c411e1dd4856c109182157035c2157088854cd8ec1214f104593b0852c8b1c1544851d1ca8ec8e546b8b38f,0x1217b00d71671ebfc50b99c1217b042f66c7]) (by decide+kernel)
def stopd7_34:=stops 32 [0x4c0d31b3873aee196b3849ae7488104335177046482031f33ea2ee082a5b3ac48846a2ee09b3867cd1cca44277348117b0cb5cc44881528f8215399a408bdbf5820e54de69022fa0ba26d7c734ff]
set_option maxHeartbeats 0 in
theorem stopl7_34:stopL7 stopd7_34:=stopg7 (stoph 337 2143 [0xc6436dc0a67c5ec96db97d70ab3c17bae7b13b340444ec03184d36889b813ae0a3d831133117044c5b0a0e712a81f02fb06940a5112f5539ec11217053102e66b7ca672089584b12e2dd2d88013b2cc3c5be40133039ed8207c0bec5a56c28a32e56d98724446c02664e14104a285c1044cf73ba00f38b291acf30b48222e12c,0x4da27f11670823421b6e236c1163245130db1d9a7b10208b6b822be41cf60edd08ad839ec1188abbd880682d46b619e822a62f59f769ae88a780534688a5811314689fc451c26e25e67c48e3113e822862f6c48cfe261f4810bf887d301108bd9970db9feb88cffb4d67f0e17f43ed0a6917f10e20]) (by decide+kernel)
def stopd7_35:=stops 32 [0x34810a2be4b205097d1a0b53fca3447d0821b7be7940486ce14208303ed37a26126ce1fac14f3de2010e3e6dd4190e853037d908331d106de2cec1416cf394182b55bc20866a98f7]
set_option maxHeartbeats 0 in
theorem stopl7_35:stopL7 stopd7_35:=stopg7 (stoph 461 2195 [0xcc9f228718e913b8ef4464c1599e9ee88c788abc9c1148aacefd781ae91538ff4462cabc8a1c11518a453e06fb4b1c8a6c452e284526228f33131f488c38bf914593d6450ecf22831bec7107489fc2306227b044eeae08bfab089cc9b62089bc1135841133845ec0704e3f91177026d822e642845bc5e4d46a644b6045ac201f,0x18d88c5c4626230f046164d674469cd7a45b623070dba45aece991818ce45fe4dbf48b4c45f62fc8bdc45e622ef117591173875a4fa63a88b8c45be22db0759d33916b88b4ccbcc7d2459e11a337e96459622c71161808acc45560dc1bed467a54c1cf915f908cdb3f9603cd42ff65e63d90465c0436af4e450e08aec456e08a,0xb4ac39e465a63a92fe2722a3046ce446c6cf235f11ad88a8c4666231766cba45decf234301c468c46ae22a35791a988cbc46264cce469e046cccfa45d64e469613f93e97e919588c3c461619798ee446bc45ce4468e234302232b6771d2c8cfc9fc8cec466e08ccc88cbc465657d11ab34e917188b7c0464e0b7f64646231f01,0xdb64708eac11d383702d4470d9fd397fb408df9391cb88e8c473e239b0472e236f16af91b988e4c46d64e982be88dd99748e3c5238b0470e2fe4706235721708cec119184cf640491bf88dec460e230332b31cc846ee22f7167b446e67611ad88d5c46864d89919b88c7c5473ce765a63a9046dc5fc445c46de22f31611b590e,0xbd93923a309c23c367b611df80f817fb23731526477608edc223b307dcb2931c4888d88e7c9fd88e5924e08a2be823af05f5e5e1f11c76791cd9397f0bf]) (by decide+kernel)
def stopd7_36:=stops 32 [0x1355fc2a5122ee796411ea92bfb811e1d2bea7781350f9e3fee3bc4084a34236816a5fc836f0af65c08bdc450423d009a91f3402d57f247bea7cb4fe4b284be8f92816a85fa84266f9468dd]
set_option maxHeartbeats 0 in
theorem stopl7_36:stopL7 stopd7_36:=stopg7 (stoph 377 2289 [0x4478c03664fec33fa667c476c67f13acf4aa07fd97a16a623ae1f758a75fa23a6ce98fb045d96a49d1457d0217d785efe4cb44e14ee7b6081f04504d81fca84c42af8843e5e05fecff4a93104421c92fbcd3928d56a73fd6c66a17c7da03f826d8217a3dd3824f61c52982b55f18337d2b6202b24df91abef84d2b2818cb00e3,0x890586deed389038053895112030db12cf33f87b0dc0b5cff9e24eb60850dc4a4933c0b3ecbf953239e8ba55ec555b0a891282bec07355488ff806cc23d834a228aa9fda70688fd93b6c2ff625e9b73e23ee14e043669d01a6d047cc83a93a9888f7812e7cff44124a447ad3fcf744ffc88f39147225441da76c3702d5ff9a96,0x27d0112175b416cb68970412135b52152571b9cd68d0a0406cca1335c18241e12db046512c5a30cf93fe441]) (by decide+kernel)
def stopd7_37:=stops 32 [0x209bc2e5814e1973ca14808bf862615bdf5427984f13fbe98f6117f0c366b7aa59fccb47d04682b7be88fe0859d6f3ab1fc12c5aded1e98ff34d7ee685ee104d51a315089fe921204d07cee6902047a3811e3ceff]
set_option maxHeartbeats 0 in
theorem stopl7_37:stopL7 stopd7_37:=stopg7 (stoph 186 1154 [0x56eedc495df7c87776e915f7124f126bb7fc59f24d300925ab1302e67c935cb7fdb0491d5d7ec934c248e02e661c484d0499e2b0e8558eeb9bfe25c598794b9e813f9265824c7049864fe024662463125d8918c5448bc497e04e24560489c9fc0488c12558121f12519b092ec02436249f0125d80919d9e2125b8919c490e6c1,0x2ff0bfff5c784749c127721113593024db00939ab8f5e24de427ec37fc49ac801c75ba12676ff87f65dff116eed26c125f]) (by decide+kernel)
def stopd7_38:=stops 32 [0x67cd5df6d3bbe09f4c7ceab1010daa347aa36abfb42e236abebec8fe087bd6f7d71ff710455842536f4f944f743a544f51fe10e30205010131c16f44c24b9e50e6da19609378e5f4f951d0a6420d28fef]
set_option maxHeartbeats 0 in
theorem stopl7_38:stopL7 stopd7_38:=stopg7 (stoph 231 1183 [0x7c4b89a282ce3c0b95db8170a0afa24f74787ae16b0a7b0f12a759275a3aff24e7218e49e62bf62a38a692649e61eff926b93cfd493bc0a4c93ad1c93aca382bfc939c47149849cecccf10562adb10789d703f5849c60f00e17e49be0bce3c4b849c60cc24df470e2b72fc59c7d72b015fe04eeaf8e9c724db0a7d7f99c531df,0x128f9570946c98811796f4557c45bc944c1c2f2517163a64a1e0a9b68ab38f2f024fb4784a2644a1e480850c10418b6e80fc942c1c941d6f2503049fe6c24fb075]) (by decide+kernel)
def stopd7_39:=stops 32 [0xfc21fc1225eed82a4737d2f74ff602a57b823d947df3fbef32b3fbee81693d89e8fad8445f2c3eeed1eb97f04b1b7ba2409f1f7768854127f74397e8269e2981bec84c20d7c29c32abac6027c98ff7]
set_option maxHeartbeats 0 in
theorem stopl7_39:stopL7 stopd7_39:=stopg7 (stoph 205 2376 [0x8c79bb228b8e0d1da4cdd90611c0556d8ec5b156d86d4d71db65403f26a288760af9353b368257c04bc3822d017621b40b8982be8d2c7405e98b6b8840af8756bb11b12179343fb4ac25d2fc2dcaadf18f0ead3625085c710e2359a6fad1cb442d310e20d34e6beb8269cfb7781705234e7d89be69ca49c18c42134c5a178870,0xf7582d0f1eb86d4234bf056f]) (by decide+kernel)
def stopd7_40:=stops 32 [0x2634240418fb7b818c650c5c052101fe90305c9f1493277dc8e97f75702377b48e17f7448137774397e820cdbc5210b08d1d3864ff490903583e0ab8ee115f0465e808bf8240c33eef]
set_option maxHeartbeats 0 in
theorem stopl7_40:stopL7 stopd7_40:=stopg7 (stoph 211 1195 [0x1c4c0cec4025fe2f02fbcf25c3099717b01f75c1af3c47b1684b7e44b5ef7585b8a8e4b660bf257b08258f576e896ec24b6e0e59496cd1c45872a64b5e45fb1258b5788170aa3a7ae12d584969d5cf624c5db612d19b0425a312cf92f62904b3e7695bc4404b36412cb80964c07cf6d84b1e6cf611c41302e576e4b1640a0f1c,0x6c43b6ccfb6098fabac976c98098d8131701558b1d57898982bcad88a80987ab221b09858975c04ba6221704b9e130712e58971d]) (by decide+kernel)
def stopd7_41:=stops 32 [0x29c34c3eeed0e48ff0ccf8ddc27e63751574c9dc11fe1ce993b8442515bc21fe196196f2511fc614ef08809030a6a0220240c126bda7d85231743a2494101098d148121c27f04897bba480871f3ed20cdf]
set_option maxHeartbeats 0 in
theorem stopl7_41:stopL7 stopd7_41:=stopg7 (stoph 270 2417 [0x4c1e779826966c4ec982c12f98e2913470225fb226071497ccece394c4d0c4c0625ff12fd8412fb9d92f980e496c133f0ab0133b3654c422f11784bde1337278e2666ae56639132f11c467c4cac4bb6412f584c8e7348264e25e7564bd639e4038991a3a64bbe5592f382fc2c0e4bc6132317e1ce8925df12ed82f1d84b4e991,0xc86a689bb898ac4c4e098fc09bb80988c04c76f626e6262707c263f2263b16f04898dc2239bf24c66136f13178762136b13158989c264c466c2bb04e39c1226ce13104c3e775c38640986d1c4d8c45c51ce0904d7c5104c3e7625c261b47135b0994b5eab870c8471357362769c4d4cd85760b389a788b84c2e0cc2613670e98,0x4e1d1c4c991c5af51c4e0c026fe137b264]) (by decide+kernel)
def stopd7_42:=stops 32 [0x4ce193f8457d62025fc37c57df940f6d7fc85f427c4c7cbe69022fe089956f3db1fcd2044588090304fa3f18644044ccf813e9f5d2385fdd1204dddd0e5fa08336f148417f0a798f7]
set_option maxHeartbeats 0 in
theorem stopl7_42:stopL7 stopd7_42:=stopg7 (stoph 283 2438 [0x7e01f87e4cc64026e0296dfedb2de84edc4cbe107ed84cbe6d3607e273e3728b3ab63a73be509cb898dc67e6cd02e132984e6c826335613fa04d4d31132b9b3397e132d84e5cefc262f5743a14db6e3b448b0e78487265724599e1a4ca6f627260991d9e5a79489c7921af36cb4974f292932784e2c4c9642723dcf4df605c10,0x89a7c52c702f09aac27ae09a9c4d46269f1789e989a4d5effb6849b09a6d1f1c9a3c4d2e269320fd0134795f13b7244cbe02874710ec4c04f8c25c59c78d95d86601f84d160268701f02fb268313339b1133f87a644f7c1f933195bdb109ed8267b20f62266f22677001f8999decb7933984f5c164cde104cd6f64cce6c13d30,0x20f44f9c135f89a7c4d7626b72d7c9accf4489ef89a5c050e289ed89abc269d9353]) (by decide+kernel)
def stopd7_43:=stops 32 [0x6c87f0c71b78a484bf8d0ce4f61b285ca1902921094a3f8638dbc52425fc4a42b53d91ca1d4afe50641894d3bee41094749fc2bd9702377a09691c27f0489bbba1cbf41066de29082642677f]
set_option maxHeartbeats 0 in
theorem stopl7_43:stopL7 stopd7_43:=stopg7 (stoph 263 2448 [0xc489a2d1e226db1526870281626bf564d068f131407135d81403135b913fc4ffc4d66a933f813fb135784eb099ec9c99dd9e027ee026cf22a6244ce68f2fe474284d56ac9b5c27ee26d3022c393679021171e6f27a513f31353ab239361899bc589f789a8c9f266b57d71136584fac4d8e09a7d5891333a3c7689b0c02d8047e,0x10c67143f08270f138193ed956c42876295270b3b77c50dc4e264138389bcd9c09c3c4e16051dff927075450cc244727033b142f67142b0541670aa7e98a1389bfd1c9bac4dc614231526fb02a937b89b9dec507c0826ef04de6ced91c506c20071c2af771ea4dde1417264dd626e7660a09841371bdd605c140f542936f9173,0x2b64702956c95b26029bfa4511d5f74fc5]) (by decide+kernel)
def stopd7_44:=stops 32 [0x1d5a13d97f0419b78a40df4848417f1670b94ee4ae85d21909547f0a704b78d48fa5ce84aa5fc1066de28829c827f0c3529f452425fc29c5053ba7fa171afe50e4186dd3d8a48434284fd42850c9fce2029cef]
set_option maxHeartbeats 0 in
theorem stopl7_44:stopL7 stopd7_44:=stopg7 (stoph 264 1298 [0x4a4e04b273713a789d2c4e8e24db0d7939980b89c9d0c9139f818f272f139d89cdc209ccdec9cbc20b5fe4e46271b0fb09cac67271f138b8f64e4e22e091d57fb157a8e44de5ec532723138fab0409c6c4e2eac0899cd820d7e549bdc1526fb0f01a3800e3aa22af771c9c4c205c1afcce3b13f12e26412e0de349e110ef300f,0x23800e381157bb8e44e62773151293c38532393c18504ede2763010dab91c09d0c089dfc50a4ed676ef949dec24eee45ffd813b99b09c9c19e04ede276b0163a6093b384e244727633b11217b33f9505a09d7dec09d6c17f275313ab8275300266274f1463a74ed04e96f60a3929585344e8e4]) (by decide+kernel)
def stopd7_45:=stops 32 [0x1c6defaf041977c2149fde4210f53c8418484f9edc2bee8ef7f72010ebfb4fefc882fed3240d120bdb5193e8638dbdefc52fef7f08827f70af843a725dd920689f61a327d16714ff]
set_option maxHeartbeats 0 in
theorem stopl7_45:stopL7 stopd7_45:=stopg7 (stoph 345 2506 [0x89ecc4f5627a30a6189e4d5e4f9e27db13eb89f4d993c7a3c27cf13e589edc13e3b393d389e7c297e278b07c27c313df8cfce08a29568fad327bb13dbb314bb0244f66f75c14b7564f5e027ab13d3ab9fba95c93bd89cfc0a59aa1ed84f46279f560a578279b13cb89e4c4f1e278b7fea5924eee273b662956ae3e3a5b229461,0x1d28dfc70537d5f727ab14099269280f14058a01c500614db5613f1801cf06727a322b9d2790450429aeac9f7c11e848cf5c76c770f509d73968e455c4e69247e13ffadf27fb13fb83c9e5c4f264a249fcc4fde27eb13f389f8c4fbecc534d5c7a727cf67a64f5e14cb13cd900df827c32532298eac279747018b13dfb7f93dd,0x58a09cec9f4c29fea941184140f9362fbd1219277f7b053ed50f2823140fb38a7b89f0c4f7e48a4a04d9c40a69a3ebdfe29e6ae3c23940d89eec8a03d9c10a77ab27f3058f49273e502e492428171405853ac4fde2c74e19f49649ecc50dca05c500ece0514e75613f5a380fb927492c940ba394018538c4fce40831d6fdafdc,0x1d93e7828230a89a3941f8a0cdf3a5056cc543d5c7941d8a0cceca0dc505ece2a16dfe50662827140f8541d1dd94178414139d93e381503052941]) (by decide+kernel)
def stopd7_46:=stops 32 [0x9a537b859efe70489b7bc04f3ba24bbc10e6da89091ee18727d7bf58bfbdf82427f43b3427d43b143af43ad42ef42ed2fefaf042920c71b7bdf8a0df4ff68325f84093f1217b]
set_option maxHeartbeats 0 in
theorem stopl7_46:stopL7 stopd7_46:=stopg7 (stoph 286 2576 [0x78e2ac64ec3b5c155f560d723d7c718753e3155b0d780df816e95ff5e3155703415530963f44f8d78b5c8aa78068aa58a2f3a9faf1547036a2a86133d7d7e2a7ea83454ed51a5d13e23af30a60f73152b571ecd8ecd4f88a93801bf3b1523273698522a3e0ae3cdf463c7151b3b3dd043b1051387d71de631e0eca0169b395f7,0x1a3eb4c4fe1be62b36ae3d279f76c713719aaa74565c9a8e5fc25a52f72252fd39d054b85ce0ac9b3e02ce050934f64be67f3158f561b6380b3967f1149292ee4d29517a470562c5e0d67cd1918e2b0e169617e5be6948e67731583571e984d4ff982ae622e20dbeeb82adeaca2d46847a5f85296073342956ae3c559c15c78c,0x2e260acf8bf3d1acdcd098ac]) (by decide+kernel)
def stopd7_47:=stops 32 [0x208f7d04b1b68d9afaf013eaf01226faf013eae890261f4a1f3a07ea19ca0a78e404ea1037d3dd6da442a1c3da9fa09131b125ce1aa39b6bf3825bdc3e558f4fa68a4096356f54f77]
set_option maxHeartbeats 0 in
theorem stopl7_47:stopL7 stopd7_47:=stopg7 (stoph 350 2604 [0xb920f1e43a8b0ec4c8c70e80127675a4d6b225be0cb9fbc7b0d2f1c8589075987d72db959878c3ca04382660884e0820a5bf1ec248c798e3c0107579e5c7021f368daab0b10f5fe44a8b8e1d7f90e351cb02e576e09d733e05c06d72b05222e565d70b9975a0a204540b328be16adf0420e198203a0bcd30cccb80d598782d95,0x9ab14796daad0703c1561621e15001b659871048b9989a520d62c7cdb850e43a562bc629d0f2fd0127081f318f900db3b6b8f0e49c99f21cd2563a42c77e0d6874dbfb4577c57b1e0024e63a59b1cb104ae910a35c29d6c3dd32e2b226e090036cb1a562bb6f6812e8788c549401270b738f0bf0b013bd2aa4d392b3a64b68ae,0x18f5a74acbc881c4439c428a6]) (by decide+kernel)
def stopd7_48:=stops 32 [0xaaa8aa6bbbf597dac09b7a2424bb9f387ea3dd604dbd12125dcce453d3daa8a1ef9ee0869d069020e4682751021eea2afa110a2aea0f6a3f4a2ada2aca2a2a0d30237dac09b6b81cfd]
set_option maxHeartbeats 0 in
theorem stopl7_48:stopL7 stopd7_48:=stopg7 (stoph 365 2616 [0x1620a68d581d161caca67c14cd823c859299714c988f0a14298f5653160bb7458530e414c18b9db87b614bf84b88a5ec16078594bb8b7ca5cc52de0a5ac1ef0496dca585cd0703ca4cc522e45f94b3a396529615be525e29130af580a58c52be295b14ab8a47c520e295319cb294f08af38a52cbec856c77e07cc48f4020e2df,0x8b394e58078c16f97ed89b2dc05fce2c16b7ca6dc171e8a71d1fa16072114084928e4c1932e6df29c314df909ddf982e40fc7e79d9cca6ec596fa03bbf2c7e9c581d6f94d58a65c1e529b707973c581c47dbe020e29af14d38a66c5326297f14b5b32cbf51e0841c332db55a0e07bbf2c29b3576e229af0079992535629a711e,0x2e20a15831c0b8828660c702e20a198594f3b3b6676e25c59807d6d256b29db6729e36729df2653ae5994e9a3db8914cc29cf470a76d9d7330638712e20a19831ca75c0bdc94e98b729cf05cc2e3c2df2fc1083]) (by decide+kernel)
def stopd7_49:=stops 32 [0x58d9c23d820addc32c1367708413f8258dbc6cd1277105049fcd204408d41a60466a6046b77aca047c6d9dc21047bb8258d9c212468234121c2105fde0244a247d29dd584fd04aaedf]
set_option maxHeartbeats 0 in
theorem stopl7_49:stopL7 stopd7_49:=stopg7 (stoph 332 2622 [0x67db10985cc576c049eaca84cbe4a2e94372a0f1505b382162756540e08fae2ac03c3d8ab00f0a276c4c588dec2a4e1a3202c3e2f35d8e8a80c2cfaf5253ee161708540635dcfad7a9ae0715d7272c75ee5b1329ff0b098a7ec50a53ee3d9be80b079053e6ac1079b72a67b123b614f796653d64c4b853d60cc2c3b62157042b,0xb258a91c58e9cbfd91ca90c161730a8fc2029ef09a45476111d7d929f30b2385b33e83381f05eca8dc27d284b85ce2c86cf813184f64f69f49be80b1f8bd087ca8cd1c2a1f05cfa163308131bd8989aeaf931d150d829f7279f162f0fb2a2f151582a27150b8a84c99511858ac35c0fd621121e543e2a1b150b8cf57b90093c,0x12f69d620f5f25268a94d1e5256134549e111c593c524e17d929f357330a48c8381410e98e9af520542bbe2a3b579f5c5ee43702a4b]) (by decide+kernel)
def stopd7_50:=stops 32 [0x19a118186091a099421d3bdfac1089a6f08af9e7a17dafe80be845bee1558831d2de10e9c9776481a2bdc65f6d2088a0d19de08cb53e9a408834c08ddeb026cee10812258f7]
set_option maxHeartbeats 0 in
theorem stopl7_50:stopL7 stopd7_50:=stopg7 (stoph 337 2709 [0x6388df939255cd996f34f750f459bd5d1e9ee1e45c4142b29763889dcd996f34f750f736cb7c23dd85cc59ac015bab4097ed459e68b33a8f45367b1661e25ce686616054fe28ed854fe0a38b2f8a3d2fb4fe254d1a148e2cb6a3d59f4fe31db8b2ba8f43886e17315e3013391a3972ab3c750e7042ca6ac42c7b9539f16caedc,0x1ed6857a5ba26ea7e89b7ea71d168759edaea06dab396d82d06b5d6cb776242e16ea69fa05ccc60b3facf4b52e0acc3c1ae32e84e7778b058091c0d7466b05aaba3a52149a73b5e78ba525be214d30f3dfdac73e3f34ff6a74091c02bd619fee622bce1d79dea667068b3b85a9c59cc21575c0fae6650ec70e24eb8915b3328f,0x23cb538b499d850e690e953298ea9ee7168f00dfae74b2fb43b160520b458a081078413104b2da04]) (by decide+kernel)
def stopd7_51:=stops 32 [0x413b4fa212bfbc08e9779ca09fc22be411434820542d0109a53f9c5bd425141cad18ea02088a1359fc96c7d26b5fc96d627db42229fc68ce26f50320c3501456a0821d5fcc6c822f6ac64226f33331dccc4bf8404e8fef]
set_option maxHeartbeats 0 in
theorem stopl7_51:stopL7 stopd7_51:=stopg7 (stoph 225 1445 [0x593d7ec5bbcbdd705bac8ab9cd8982dce0ab8c15738a9fc51da4d82dc62f2ff655c62a7b0b718a2dae2adf054fe297bb042dae0ab6c5e153d8f6156f905ac16d3272adb0972bf1d9516b30efd5316af085aac8a956b805a9c0982769c5a8cd9576502a62d3eaa70aafc542abb36542ab736547654ee2a3314b3bbf955993c710,0x564e4564e2b23158fb3958d8ac5c9cc9a95898050c27e561e4cac2c82a0b8b911cdfe5f693f4e560e1713157fa3a705c3c93f02b03055fe13e2649d604f1f3f7fa4cabec2e162af715170709f4cabcd5170336262dfef69f8b7bb7f8ed382de62adf1732aef157]) (by decide+kernel)
def stopd7_52:=stops 32 [0x1b5c1376eea2a3fc21a6bee9080b7a02289a06b87f0869af88aa066a05ba5c5fdb0b7d06f61ae8a229fc3e4d2df08a1e87441f2411fc21a6be22a819a816e9717f6c1f212adec80d7f3b527f708332ff]
set_option maxHeartbeats 0 in
theorem stopl7_52:stopL7 stopd7_52:=stopg7 (stoph 194 1478 [0xe0ce38fe1afb82df95a38428a95a9849acd52b5705471ec221bf2b372a890a9aa56668e56a64f8900e784838c95442b4f3628e5696053c710a95a391512b43056562b2707c2b2f26256464150acfc98958f8425636079fd52b3b00958b8acdcda2a54accc404e10acbc0a8e56564565604f3d45b0bec1672a19a70d409ec05c1,0xbcad9c56c66c29795afbd880a71ea2567e370a256b62c72a9c8e272a2156b8a93e9144484e0dca42d]) (by decide+kernel)
def stopd7_53:=stops 32 [0x1c97f7841931d068905f6e82108c7cfae90817ff816ed7d4657f742d216ec7427216ededd09e85ba7e8434d7dd2105fdb05b857b777ef2055fcedcef08a2e8748407fdc0b74f70869afba42026eff]
set_option maxHeartbeats 0 in
theorem stopl7_53:stopL7 stopd7_53:=stopg7 (stoph 265 2778 [0x6702945efd502577b50bdd853b4095c0bd88204fa2f6e042f6610976aad6c5ec60531d47fa27be0fc405ac4b417af08c86cb417ab14638938ed48c5e9c258e9c14c72d105e8c99c94d06a104e3ba722f3e22e271dd3905e6c0d0538bcb88e233e2f264f1c5e3cd91d3a6ea4822f16117872612867f8b5f1783146389388bbf84,0x42743d5bd17e3034a2476fc27d43d53d5bd17df0039eac711b7e317db634073c0345028e2fae2388d5445f4d0d01a840b2d2fd3fd47d4fd5bdce2c16b7c63f4f1c469c6317cf02f9651a739b59b1e985117c70a5324a9c29739355b1fcd42f5e4a34834daed02873647017c3017db6]) (by decide+kernel)
def stopd7_54:=stops 32 [0x1b89b50cd4feb22771e51f4cd57f7ef45915dc794d27d29b426d10943f69a46e29747f11534b7c228ea146d081d3f8434d7db08aba6de40e9fc334d35f3b91fe10d35f6c19adbc533f70b7c83a6def08043a9b04e440ff7]
set_option maxHeartbeats 0 in
theorem stopl7_54:stopL7 stopd7_54:=stopg7 (stoph 270 2808 [0x2d82c4b162b82c3f16198b08c581601bf0a78e038e2c5350e8bffa396278b11dbfcb0ec585e2c1f160385fec203162396258b11d3ba586e2c2b160d8b00c2048e4e0be7b7fcde8bfb93858864588604e38bf988e587e2c3b161b932c170bf78567c0bec8760f912e1738bf5b3e03ee8e58662c2f1615922c1315ff85f9c203ee,0x622a56fe279db0ab3a5503e0533964182bf963d8aa01c315f94a9643932c83156c2c7f163da3951d9bacf8ed9cccd4b1dc9f07781713181b0c0ba39596398b1bd9c604d1e58d63da5478eab37f8162f9396338602d5bdec72c5307b490fa27027d454601c16319df2c5700c018134f96218b09c581e2bfb07d3d796278b17c16,0x19e9b1164788f2c8b39e8549dd62407856aeba5cd251a6bf99dec9295f716052472c87027]) (by decide+kernel)
def stopd7_55:=stops 17 [0x1fdf70adafed3fb8b6ee5fdcdc18a9f5e6e15b63a16ddcdddb0629a5fbb8f857f3371f5fc57f33734fd]
set_option maxHeartbeats 0 in
theorem stopl7_55:stopL7 stopd7_55:=stopg7 (stoph 150 2847 [0x8b29c577eeb99f0b2fc2f72fe7c2965bb32ca3047d659760becb2dd1cb27c8a0b4495af92852c29417fa91a8705facfb7cb2cc595e0f2fc2dbf06c96558b29c59462c9f671f9e054fe271c2c9b001fbda7f4c33e83381f4592e0f85beda2c93164780bf26e7cf0113164d8b25c17f9e5f62cf2c933607f1c43b00fc2c8b0081f,0x9fd26b32cab058f83273e596e83263965b]) (by decide+kernel)
def stop_d_7:=(((((stopd7_0++(stopd7_1++stopd7_2))++((stopd7_3++stopd7_4)++(stopd7_5++stopd7_6)))++((stopd7_7++(stopd7_8++stopd7_9))++((stopd7_10++stopd7_11)++(stopd7_12++stopd7_13))))++(((stopd7_14++(stopd7_15++stopd7_16))++((stopd7_17++stopd7_18)++(stopd7_19++stopd7_20)))++((stopd7_21++(stopd7_22++stopd7_23))++((stopd7_24++stopd7_25)++(stopd7_26++stopd7_27)))))++((((stopd7_28++(stopd7_29++stopd7_30))++((stopd7_31++stopd7_32)++(stopd7_33++stopd7_34)))++((stopd7_35++(stopd7_36++stopd7_37))++((stopd7_38++stopd7_39)++(stopd7_40++stopd7_41))))++(((stopd7_42++(stopd7_43++stopd7_44))++((stopd7_45++stopd7_46)++(stopd7_47++stopd7_48)))++((stopd7_49++(stopd7_50++stopd7_51))++((stopd7_52++stopd7_53)++(stopd7_54++stopd7_55))))))
theorem stop_l_7:stopL7 stop_d_7:=(LA (LA (LA (LA (LA stopl7_0 (LA stopl7_1 stopl7_2)) (LA (LA stopl7_3 stopl7_4) (LA stopl7_5 stopl7_6))) (LA (LA stopl7_7 (LA stopl7_8 stopl7_9)) (LA (LA stopl7_10 stopl7_11) (LA stopl7_12 stopl7_13)))) (LA (LA (LA stopl7_14 (LA stopl7_15 stopl7_16)) (LA (LA stopl7_17 stopl7_18) (LA stopl7_19 stopl7_20))) (LA (LA stopl7_21 (LA stopl7_22 stopl7_23)) (LA (LA stopl7_24 stopl7_25) (LA stopl7_26 stopl7_27))))) (LA (LA (LA (LA stopl7_28 (LA stopl7_29 stopl7_30)) (LA (LA stopl7_31 stopl7_32) (LA stopl7_33 stopl7_34))) (LA (LA stopl7_35 (LA stopl7_36 stopl7_37)) (LA (LA stopl7_38 stopl7_39) (LA stopl7_40 stopl7_41)))) (LA (LA (LA stopl7_42 (LA stopl7_43 stopl7_44)) (LA (LA stopl7_45 stopl7_46) (LA stopl7_47 stopl7_48))) (LA (LA stopl7_49 (LA stopl7_50 stopl7_51)) (LA (LA stopl7_52 stopl7_53) (LA stopl7_54 stopl7_55))))))
def stop_x_7:=toC256 stop_d_7
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 188 0x3ffffffffff 0x40000000000 (ofL [0x40000000001,0x1000000,0x1000000000040,0x40000000,0x40000000001000,0x1000000000,0x40000,0x40000000001,0x1000000,0x1000000000040,0x40000000,0x40000000001000,0x1000000000,0x40000,0x40000000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffff]) stop_PM stop_QM stop_C16 stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nx:=stop_x_7) hs stop_cfg stop_l_7 rfl h
def stopd8_0:=stops 32 [0xd08212a24449081068317d50aef040eb40ef48087904fd0c2083a044a1640a5454837e9e90585028d026d037504953620aea067a76200356fd]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 756 191 [0x1858c8fb61c72304a281df884126e440460b621851083504a1a72588c8f85bc80808582840b109790cb906914104ac8944102f355750c94318c2c0a7419f322ccdf5acb10438c631858209463196f0b1041431858c10438c6319e7a2163041e620254647c042c6082518c677e8858208be3191f32742c463041e6205c43bb654,0x28c647c42c63182805fcc4a88c2c118c78d130923e02160820d08313c13ee446b34a11af5b747fc3ec4ed0ed7ee6e9052ad493125349bca91c89ed2302c6bf436f41aa928137d53d1c95dd5fd07f91f0ff911858c14f18c7cd65d04424463046304a2329d2bd123f49d6dd28ff133244658b7e88e4744630418cb511fe2340ab,0x8376820c420ccc4121d2fd2574a47c97442c1432977a7fefb9472661f322315446318db040b82d820b61aed48fceef0e92925449bf27b4b62c920a05588c2c4647ca825140efc42ae46e9a3a5a1191f018aa2323e202d85828410d635017d5ba2885eb4647c414328cba54e814ac3664455104a318c647c42c1405cc50b95041,0x40442323e16083041042a0105e290a8f7d13e89ba1fdb74110952f777f48690a79101967cca1520a0558858cf7c1045f1bb5576374a891f10b050a0a2853ccc50d4cb884f0959f72e64cc11c92891f10b018ab523e230b14227]) (by decide+kernel)
def stopd8_1:=stops 32 [0xb80dd8ff31122054a3e4d0820f730317bf03e9a4088b1012065ff82401075eca442b387f302f23f84574e22c4ac8097d0caea64988912c10094fd]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 872 246 [0xde2810460b086b09e8219c10c68fe10bed7c217c04218080f03f184211528501d2d1fc1c3c20663030f803e3010b6085709e02a19b0114c082686810a60213c1c212c108e08431af841f82c083b208370161066020bdef8415ab038641165059fbe0e16108170c029f811594209c04118081f07081b1ef850b1052a8205c1c1,0x7c0b96056f02a58131c0986046b01656c820b80fbcadd69aea4eadeb8e8465808c7208c3045f904498085f21081e5c03a79038980171c02a381022b80fadcd3ce75f08bb3616103623f842f8422a045b822cc115e08ab04538228c0844f9074f089b044b8224c0fce23f844788f84458221c04418b087f043d8372843b821cc1,0xb9e057302a78012ac5822d9b024cc125e092b04938248c123e41236042f020d80fcc8dc6a3eacee6122e09130121e090b04838240c11fe08fb047b823cd1f08bf044b8218c108e082f041581fac0f8e08ef04758239c11c607af03cd81d8c0ea606eb037381a9c0d2e08df046d8235c11a6068704678199c0c8606330303817,0x97b021dab0df00977012e677c256c12de2c3777e9e3be1c25ac1bc259c5d44f01d5c0e3677c5f29bc258c02f393c154c580733d6fd095f20254c8256c04878242c1423dc8255c1be12a60230c1136086704258a106601fbc5840d8094f04a58251c1286093f049d824dc81ecc0ece1de0e2e06cf034d8420a5419ac0c6e0178c,0x5af426bc04cd80917054052a08372079f2075b039193e81a7c805ef02e9815dc0ab6045f140398e8bedbaef026ac24f8209a715009a308b099f14266c5412a6412260231c5084f14280f6e4141c7c0cde063b205eb2782ab9b0107c07ee36db51755f516132e09931be3bc254c0131e08230131609872136173a81306097f020,0xde09eb02fd80b89847c26bc133e097304af8279c13c609df04ed823dc13ae08cb044f821bc10a609d304e78272c138e083b040981ffc0f9607bb03d181ddc0ebe09c304df826ec136e06f704d981bbc0da606b70351819cc0c8e063f0305817dc0be605d702c58161c0bae2c64132c095e047702318108c07f626d34bf50f557,0x3b852380a43051f828ec0146eae0519828bc80a2b3b830780a23150281cec09f767a0a230b3a1d8144e0288c8288c12fe76ca81406760143e1050d809f327060b297336c0e05c4140a0b36209ef05a1082866050bb3814260a0f6605c413d60b6c06072170282c20b2a140e0280c0c06009ff0209fb3b05ff117027dc827cc13,0xb5c8f682b4c1452159e0a6f030f802b2c014d60447c4158e23e26158600a6736055f82aec014c60a33055b83da0ab3055782aac154e0aa3054f82a6c152e0a93051c852f8186c151e0a2f202a2c7b0a8715415061d853f829ecee14ee28539829bdec29ac6e05338298c14beae052d93a852b8b6f0a530149e48185c14560a4b,0x2c3c161602c1c1606415fe1d857d8415ce0a93014f60189c3b830780af720af3057787615d610573828e429dc0c4602b8c985399b02b7c056d802]) (by decide+kernel)
def stopd8_2:=stops 32 [0xcbfa440a9410bbc03cbdbc015604c40b181a4088b1012065fe220c13f5edffc3fe87fb0ff21fdc3fa85790aee0690222c404818c208c80c93fae5f]
set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 538 708 [0xd55248fe9f40a1be6ba8ba09885564ba9d40a0a2d8876204f6256a1ab37d8efda3bcbf4ff42a4e8c47d8e0d7a9bceaa1230b9bd1103ec52365a47ccf44030ef63884c5fd6c6dd1a91282e3f40a035c49d5bd2a0a552244088441440eddd02214208bda3f647a212e85fa18e99e889754eb22927f2ee208c1ae16e9fea12f5dc4,0x71540bec0b9c160962e540b9ec2e684573898170b5ccc1ce65c4168d04d03ef34555f955c2a647d0b88a854a67ec4c0dc10eea4d1dcb7fb8842645c6d55b0a8b14d16f1db636aa14a66442c4ccb9504560b820209b13a88a5e4447d47519ebba081ff6ba50416c43b1027b6c5ec65fe68ecb748fa5e8d3f444ea3ac3a216fd83,0x406304265340b8c6c99ea9e959742c69d8e3050dfc162a4ef40b75b04118c6c1c89dea0e8a18262bfc91e8c18c681768a01948f44689f46083badd23b7a180dd881b78a1dd67901431d882b56490508c762212deafc9970ab397dd]) (by decide+kernel)
def stopd8_3:=stops 32 [0x43206902077a2b681890ad63f877865be00c0d2045fce2deb17f7ef048197f8883202f652620042b4814f0af602b4fee4010147eedfec2027734811162023cff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 630 812 [0x48b953039104630118208db06acfa235337a48d7d8c76247c645c4c42d5f468e6ed91040b88b7950da8ef53755755f53b2923b9e1b442bd0a37f6c76301a0c27d2fd0a263a33fd66e52752f46fd76ffa231f75388d02b3328fa93a3b1cf6b40969a6d4db1d8c5acd06b2d1025d4cffd95919ee9fe8bfaec67dadc742c75d8e3,0x3d5dd69d0b1ce91c5e44b89850b101710845433d43d3306383adcb8daae17e9fe8e5cd450c77ad45d7264aa10439a017c4b8298eca3ba0ea8e8595f71a8b8b27b8d7114aed02fd4298a4ab7a04f7a8a1dc4163b70e502ad00bf5c4ea62d25bc129510bf7050b95a8b60d609b132a18ec2a2de5050de4d7dc411a16caa4dc4dbc,0xbbd20a079d1577254b8ad86d34af4cfd9d0df50a3a6e2eefb2f392ab441431c46e0287686b774834a26d56b647097cdc8744f9fa16ebb010a221e953f5b75d59ade7235f8f347667a9baea498fcb667ae20ea627ecbed85d6531f9420421158f1055690b829884b5b2da25c1ce223ff3ce508a04ba0529d10ed3b891ce748894,0xf68685cb77ae49a296d711346d8ef3c0688edda3c6880c4ef2c88a5421363cd28113b2c49dc60e6556e76695b12b788329413b8f048cb1d885]) (by decide+kernel)
def stopd8_4:=stops 32 [0x9132245fdf2bf29042ff1106285ec52c4038805012a0c3c2c181a4088b1012fe1aa8fde197f19c17b0bf02fe06bc1e081a408bf820eb5bc7ac2b781ad7f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 678 432 [0xa2fb02876183b4c1d9e292f9b99ed8ec3b2c1d8ea87618a1d860eab1425f04c3afc028a1d26761cf60ebb075b83acc1439cd54e1d5e03aacb3485c0ea7261d4682e6728874f8761cee0e9b0737855a4b0e97074983a3c1d162873d83a1c562e2625c55012ea1d06ae3b2b171322e5412c39fc3b0e7b01cee2d0204c285ae0d4b,0x570261ea6cd07a7b387bf28909e741e960f4701e86f7e6e843cfc3b7ff2b7fe1e76770f37079980f2f079583c9c1e460f1f078d83c5c01e260f0f571078583c1c50edf078196890eff2a877d8485dca1dee0ef30858e43bbc500eeb1970a9b1dbb881dce405ac3b8c3b0edf08abff8b97117feee01d860eaf6781d2e2873f88f,0x87cf83e6cd8ec3e5c1f2603e3c1f1e40a387ab84e21e5e0f2b01de6761dbe0f8b07c383e0c544b99d079383c8c3b0b5a03dfc052a2d731c0b8817c03dec279807bb82c3c7c1e3603bbceeb15e92a216798e1ea60f173620f7307b7a3a0f4f07b5843c4c47eb88ad81ece0f63362ce01ebe8e21e1e0eeb07718a90548f87ad80f,0x1c8100307ff841ff63387fb8dc7683ecc1f4e23e0d7dc0ff307f783fac1fce13dc3f8cd8533ae7b2bb122d43f7c2107b850b0a1fb60fd7223e3b00fd307e79200fcb07e38ce1f860287df82ab7940fbb20100fb7556c9409c70fb3087d7876540a3b0fab0ee25c0fa720b0fa307c780f5b67879b83ccc3b0ee711f2a83e3c163,0x823842086109880d9b0dc40fc7bf100f01fce76161b0e1083795499473103b083c4205610030ec0fcb02206e6c455b040ccd8205e02e2101ffe4550ed07e395bc04102b01ff6131dc445c5982ab88136c102702046101f08406c7bf00ff720a8f61f8645413010405c08098a201e1d86c184a80805840]) (by decide+kernel)
def stopd8_5:=stops 32 [0xb081528f9252684109517f08318bd87f8682f5161c62fee3fb8c08b5fdfbb7fbfbe63fc6485edc18d93eac404bf8c15f5ee034405858510120711625650ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 793 454 [0x5f77752e2109b2b981713ae083180b8510530588457340b3408a92172aee81668120105f0828ab820b6abb824020ae6c5994cb8555c77a8082988b88b788278a88cb950412c020160a07f99d87e98362c27e0a33a4f8540412c2101301fde7693428a05cc45288426c2950fce51047050a200e1df6c3782a87f59d87e79b05df,0x710ee0149e1080443cd820cea9520a8885bde74087751107088182fdc43fc21f610f70879843bc21d610e708718437c21b610d708698433c510cb08638430c217e10bb497125da5dc42dc541cbc216610af08558429c2146f70427c21360425c2126108f0845810870841b3883f83cfc14961020f610770839841bc20d610671,0x6b788167116307a3848457c265441cc5bd08ad8454c268294c2e72221ef70455c22a632e052984994110f360837aa3b892652a3bb608a78114b08a38450c0227e112f05958044ecd9501cdcb9c9ec1137051dc044cc225e112b1511270399902cc1117022460111f07a180a4f022360a5bc443d5c106b557392a4088b8111309,0xf0235611a71988d190256e4a3bae08c1828501cbcadcd4467c5119b08cb9b0464c08c79b0462d1db10be65caa60e7e5e65dc3bfc58511875608c1a3a1262aaf3222fe117b20296c82a08af930446c8041ec2f3221dc2e623728ee5403eb8b36c49deb892f32d89302e083baa22ee045cc22de116b2622ceae07a58106d7aa0e7,0x221600a633614442c2186108709058481c09019d9410ee5447fc23f61d88fb8a88f9847bc23d611e71efcf607fb9dc414be0468c6e1f8611e308ef9b0a99ec07477b88ed842fc210604d99c2951ddb1021024085db388eb8474c239e7620472c238e4d850470c237e2808bd954458c088f920743083f9dc46ec08db846cc211a,0x1429efc43b0a5428988958444c8a0ee3b10d3084584848029acd89b0433c502e14772ad8242e1024267605c0ffb014ce10ee24d0224eae09079b0432d532e22b6660863b39970a3b9504eb8]) (by decide+kernel)
def stopd8_6:=stops 32 [0xf9252684109517f89217b0db0d05da408a407c846886e420ce8041845fcc4c3ef0970044106190f140d2044388b12b20240d540c8992622418ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 789 1059 [0x4754490d98247e76d89a11e706fefc11cb2a5d1dca30b26f11af11f423160b11830091d8a08b38dc113f16519a887182c3c48dc246601217054bd046ac567d2de22ae1dca5221be1048bc510843b89158f7121031121444bc222e1d886d8440913930488c52a3bb62121f0243602e152758890469c565d2de22a61dca3221ae1,0x6dc9f67d119708bf931dca3221ee133824ce0422a3bbb0a0bd808b7930451c5421e60f2db0b988a9b1d807851263024be0a3b950a97a24b612570236677d9f531dca3221de11db60be23d6125306e249e3df8ecb992a3b8c24a1193082b61654116b2608a1a5fcc492c7b887582c3c4b947a08c792605c10e70b376d88776c12,0x3a44a7c2536aa2c4a5c25260a251e128b094394712833b127f02396fff127749f205c11c7097049bc246e76147a8a8119f67822ee370453dec043fc7593559d345f7e0eeabac90abb126b092f813ce2466121b07bf28ec77127352e8c2ca11bb08291f0466c9c117314452c226e9424043ed5e9e449bc24d60490c152f4ba904,0x6144b7c3b12db0881a4790b12d7243b04504b4c545521360881bddb0a47d0ec12af009438475d24cb622a144b2c2712c70256e12cf2127f0ee4a9076096580a3b925c96204b1c3b2ca404b0d5c12bf095d9023a67793244095b845948512970ec2c4250e2de256611cf49b398255e2cb291094984aac254e425462893f9263b9,0x8dc4c6c22a097581300f8212e21083ca0262e6c2a912448130709738408e19dddb6223e84c4c5cc28979909879d9497d06626164260e09166be648813030812ff097d8a9bb2c4bdd5825e68e8cb825de12eb362625ce6c11071972a48d3ea4a4533f61efcaedb550498220ef713bae16abd4902e7b87b101526908f71025c613,0x268e2826867605414a849a04b6d5c133f1502e263b415b332897783389b62110b099d84cdc3bae2110b36544ccc265e2a26561327026460457711490e7dc4c7c0985]) (by decide+kernel)
def stopd8_7:=stops 32 [0x488152421f2ee10a1fd8729ffa0fa690222c40481aa214a85710446062c0d2044588090344415304ba204c0221c40481aa8191325840a990ff]
set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 554 1219 [0x89a9907bf2bbb72514108d4e171b5024309bb8135f05bb2204dcc540a7c0b867a3b10902ffb136f06e26d63df85426ce3dd0b36c769303c166eeb88d12e09b18a89afb304d6cedb13426460dfdf8262e43b96eca454ad0b76809ab8aa407826a6013470ade904d3c52b684d2c7b82803e090b85498200fb6210202947704d950,0xe8c3b13cb09e39569b5e44272611523e09c193b618336c488138f56813c3202e2fe8ec427564277ea89d19263b30a557913bb09dbad9913b309d78ce09c5ab137f0545638589d58409d39d89d18112c92273eb664ad71026f68e2736139709c98138f09c58a3b2a026f6b6a41387144e0c26fe0b2a026f6b6e58b951377204f3,0x8a058a280e1403148b89898fa7f401331812d5cc4525a325a13fb19e27c60f684fec28e87609ff813fb213fb028e2704f7cec04fdc213f31efda7205c55caeb96e05c415b1201bb2108286609f7a3827d613e75620b12e205efb65a9209f1813df5ab2027b60427ae776b499711542e2ab2204e1d9e813d3141daa824279e4c4,0x9a146717fb1463001b6145f0a2d8515c284eb364145300a2780508c028966c0fe0a2380510c0a1f83f8a1d82a60a0f828503f87050dc850cc285e2c142b0284e0508c283e11674bb8283628a0b8504c522e26d956aa57c92cf92c140f571aa96c400a98a]) (by decide+kernel)
def stopd8_8:=stops 32 [0x8bf9c5bd62fefde097f0d547ef0d2909841f1857303660d040b3858b0348117f488153a17708f04220a8440a81a4082107a46a3fbdf283f8240c778898f7]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 738 1306 [0x11713efd31647104d2b209632882ecbc66d2c1362426d9bfa5eca0fe098c88422aafc35347ca33c90ffa248967b423b1832ff8d1a097435d03bd02a0ea6580dd95bc41133d969217f128955d15f4707cd0926632b3a25820594631851da7b65f0af43fa652fbe2086d74a990bf42838126799464d21fcb3da18c977239108edc,0xc8e86f9fd2b19ca43fe9f40fe221d839ed884c103e05f63b21a57a0cb74431d4a7a29cabbadba1fd2620951efa371f7eadcbfe86f8dd558aa69f9d3243f91fcaea7045cbe5f6828550a62b9a824ba6ca1006cc08b04c4544ecb40a133f979a273a58a3a30e833eb636ea28a3a5401b61426053264cfe9f4a5eca89a449631db5,0x777b7c96e2d95145bc763b8dbedb21ebf63db24b710a006d842fdf18ec56e23df0e09ef88ec4c102e5426a112d2b61373c289fdb1d8c068295a1445b1c8cd7611e88d380a13f83afcb344b8ad0632c344168ede508d923a4d9936a4a02544d5e465944a59970a8a9ad2ed2aa66dfaac83b10bd56410172a22ded85fa3680fe67,0x8dc57aecdf7df10414c65f49c2d408dcbffd8efb22600dd85cb85ac01bb4704cf60832d485c1065f6ccc46f32203760b6e845029d0296e8876ade29c70b2fda5e401bb01711650cc18ec5c4c4083809effbe319413626020a37ae668dc24a035e09ad90d2a617df0b12e207dd6142d1b84aae24c4811efefffb18510b6e1b748,0x1b3db361befcbe20525d12826c4e6e1eff3f03280]) (by decide+kernel)
def stopd8_9:=stops 32 [0x240c7fa44cbbc0f81a4088b1012065fd2585dccbc0cf881d0588097f4c9602a5773d91036162405b834310320b1012fe18df7c99771b5065207bc40b84a34ff]
set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 561 1426 [0xba80b86fa346d8ec76e0d1da0ef1d695939230875d852dd0b0bf638d343bc61c418d1b492910bb70128ca3b0466488c4b2728a2b79af944c14206de0a1480c99115948455af834d1a5bdb12be6f52f1dbc41448fe0ade43494abb49dc9247fb780b67be3b10a22df6e202e544cb78259e0bdf03755379ef8284b381f04d8987b,0x230e2205d886d130a4b4a8b453638fb5905054328150ed02b7f672d8293f623bae1b43d9447d7c8588436e15b2a22dcae8484546fa1084d8bd8812f623515521b88ef184d76261733a94701041443b6cd7d1ec16c43b11ec10102e3b1088fe142c97c688f8eca291dc5b10002635f11dc4016b117111f04540b888f88d23d105,0x2ac5b0a3353425a683b3324b78f9123370522c61446a38bb1112e98525bc4efa63f8bbefa4b79971002ae2a65c2832f8ec46bfedb12197e9a3b18735b35f23e10ea7ef648b9df4a04a1ec2dc4ad426ecd0765ba30a5b6bd6884176e777]) (by decide+kernel)
def stopd8_10:=stops 32 [0xa09061a146a720949060ad41a4088b1012064c8d7c4c84ca2084fed04fa64fa11012065fd34c5dc39cfefbc32cfe30a6f7f629a7f0933db548920442637f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 781 538 [0x2b6cd95132de205ecc3b17af0817ab5bc51ac8771ae243b05e4c2efe282f4e42ed617a30bad9b05c6c6f5c41415930a338a3b0487d1fc40bc2108aabe19260ad72063fba92082a05d6c3b04bc8fe06e2705e5c2f3e28bb18d7cad92f9b8ac78518c6f2aec486c2f3641f8e0c8f0569818fec8cd60bcb8762ef610842ed61e491,0xff85fec21417cb1516817c74717f70bf985edc2f561205fbced22880bf59098542fce017db5bc5c4c2fc676d8523e93762fbe017c70bed851cc2205f5c14584c205f4c5146f21d891392636f102f9e10b09828be587616145f1c28de0b71b78542f862eb88762446482b7d6f1102f7e1d8bdd902f6e289b2a930adb0dbc11970,0x75c184b045d8cb95184703086183f0c1d84306e22e2134b091582881990eb4dbc60cc07e116e182f1ed0c1585f9c2ce608af08609c07e5bc10304697c600cec520c2d91fc5f5c2f9e05f0c9c5efc2f660430164303e3718033b147b0c0d8605c23026180f0505f7d58b0982c05eec2f5eb7180b0818073b180300bf7851dc98b,0xe2de312e08c30c498623c14186f56309e10980c1d82c622c20621cec620c02fde059ec0117e414186b6bea3e510ae78184b47187f0c3d860dc1630ee061cc0c37861ac8cb8829b830ce103096186321009a78122f6be206e42fa11efcaabe6be116e185f3b520c2d85fac8a546bf5c08af1781710c13876a4615d58c298613c1,0x89a148705409cf818cb14631c318610317e2831764119eac7d7048dc2d7d030aecf55378c2381fe6be0c5b8ad8ec18b301f6c40c578a310607652ab78c55818a74be26a612330c51907e58232c9a89061dc30b60df5f18532715d33b0b518430c159a8901683046382830e6ac60fc168189f141d8988622c8626c6e3106762cf,0xab8291e019274719230c8f82a3df4c0646c322e08e305019130c87ab99c18eb4708df0c858641c1dc64550c81810c7fb3402f827ffe07af82d6c046d8431f61dd5b23e20f718f70518f30c779b13429160dca093b80f6b0c7580b57046b8431ce18e35423e840799713ae0c6f8636c22a19db0632d1c234c0c6b828c698633cd,0x50192f0c95]) (by decide+kernel)
def stopd8_11:=stops 32 [0x9eed1243e92047ce8d07ea19c90214f5fda1c7e820d55bcf9441183450b1a3f9c5bd62fefde0832381852381837d1a84191a2082ce4182e51a0a70cff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 1014 1612 [0x3fade6a10df12a77a749c92ae5de7b48a74a70a5b7882397c4dd879742731032a7713795d167939ce047b9de38fc46313e21be3b298529fce34bf4437110e710a11e6ac42e3d03ec4ea47680477ab1898080c6101220da9018e11d61a6c8fa68bae21d8a1034fad81fc2c6842c16c283ec51b93ba15728d090db1c08e707f0b1,0x1145500ff3b281be67a4ed0535b9f79c4033e0df1de1b88a89d80cf8469da46ec8acca7efb023fc21df1adb1de901e2100a77e5f761b8effbefec34bb86f12aecb534f7fc367569f7fdc8ef808b8a8a0d48471c77ca0d4f8bb27d29d8fdfd014dddf35e4fb954e50f7db0e8c0a3ad373784b3ebbec0ec3e811f677c045c82a71,0xdce70243cef10163570b61d12b59a15ebb6c37c77882c4429b133328485ab063960c1ede91b25ac989221b289cac923292d2cb712f74bff2ab592e393b24f3d3da4850980907200ff3bd2f5374af4f8342510686a201fe434205a4d969be9ce96bc37e504956e52f54f5b75cf6a89bf660764766f68740903200ff4704fbbf2d,0x166ab5a1de32c2b616245286eeca8422ad8b34837cb42d898173df040b850b2de254a6baed075a754b92fb8f241d2af770f73c9d3d4c091727c77b63be588970b6dc68edb0a52c4e5f4122645873a80b8ef0df480f0a282dd2fd0a53fd41d0b43b3d749a92fe4d193da44a64631a512ebb0fb1fad64be5215b0df5fb9aced73d,0x43be95526549db280ca25224d2a5c8e9cbc52facc4f31e4d6d2ac09bc64d6e79f9f767f190a1722c76f849984042c318c630446821aea9e884b7c464c497126dc9df2804a2929b48c7c96318c6371a60b9ccb854e7b231eff3e8ca2944ac092f08085842c61e277a42e0a6342e665108ec778934da589de152970a9a4864bae2,0x4a2b2569c4abb2da48c06c709372deaee8171310482497c012766bba1442e3c0b8983b6b8bba0bf8c4e33223beb7fe4ac71185a059a017c137b64bf640a162a88014f3620f7106b2444c417deb9d8644493f4f72a29730b1da4c0fae245ec528a882b66c321b7314773883532214417ca884df20a60cbf9a3e9ee2171e2848f4,0x104eb910115a091fb53a0b7b32f8d79f11da024e868d0b9a04ee127b73a27d8e127e65d67d00db1eca2142c06774e0945e4cfa75212761d859589ee7747616504bc53f66f]) (by decide+kernel)
def stopd8_12:=stops 32 [0x10209a44138045fce2c5bdab4863ab11a111588d0d1a412ac40c30ac110874fe6361fd88981a408bfd604b7b4e1082fefdeb0810d9afee3fb8244bf9277]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_12:stopL8 stopd8_12:=stopg8 (stoph 844 592 [0x1869cc14701cd86e8700c37fe1bfb21703a9c1bce06dad9d0dad811aeb0d73a08906fdc2f1606fcd58df78530c4372371e1b8b5b8df1869bc0df58dc6f9c37c618970bc5816f702c3e14c3037be28dc786e2c235c61adf050a0dedab16130585b8deb81bd30c0d8547c21bcf0dd584353e01a6b0d2984dac249e33e207e06199,0x710c54532c38061be70dd786e4c387e131c3b12f8e1b870cd98d635f623f1c2f05c785a6c16b70dfd86f8c374e49dacc0cc37bce235e6070ac0384e1c233b7b641561637fe131bab12f886bdc16855a4c0f12e0defab835de10ab184f0990ec8e0f82c706c8705c37fe20a90695c26de125324c6de0e0981c0f037f60702c0d5,0xc0ddd92638ce1c633b1e7910470db786d7c08d818b1c5f21219970c4d8607c2f1e174321623029a6289df84a8c21043066382e0c50b0a4a4678ced9de1443b1038b62a371c5726c295ce5a38a68524713c38961a7719e219db0a678701c37d61bb30dcb806bfc4292225f1de3b2a4be279d36149ac711c2719db0ef1a430d1f8,0x580967160e3188b88b78e438a95d8833dde0e0d8704c0deb86f2decdc3abc1bde037d41b430d859df97791c427c720c934b3a76efc8207652838861c7f472c71ecd838be1c4f24e9deec25f0589c29be15d30e0b8703c37a61bc70dd18dc13ce1d560deb01bea2ef1b3f0d839d591c770e39871bc20712c51c470e3592170702,0xfa04c41efe0b87051dd444112d85115f740bdbb49cbe216638462a4d03b00f72e2cc2951d87b63b438ee2db0ac5c4c7609318a0394e2a3946404bb9df2c408df77db138e4d8a6e12fa6392e0de39262aec497c393e41f9e025ccefa72f7639361c6b3604b780b89b63b4392e2eb88096b3b83b28e498719c522e26d951c8f0e4,0x872ac0e398b775c2839a64e51c2b0340e2b63beb189f3b17471be8733c897c371ccb09c13c33b10837950cd305c7b30265c6faffbb25f1309932283b0a38561cc70e57b35ff123dd6131e40e638a0ec2dcbc1cc30e1384d851cbf0ec5b1c13160b1cbb08ac72dc216c30130e2c72cc81caf178384e6d363b43956043846cca2,0x739c24fbbc738c84b890b158b6c4c4dcc24ce0a039be2a39b6404d593e597fb1cd70d3d90b96e134e32e540df13bb6c412f8279c267c9c9946f83be3bc1d8e6180b57265097126537f8825904cd8481cd3]) (by decide+kernel)
def stopd8_13:=stops 27 [0x35b90a6d0f84d2344da691a10942973fcd1be104551a74819a84102dc82057a357104dc820b7a354103e48204aa0d20438ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_13:stopL8 stopd8_13:=stopg8 (stoph 813 1845 [0x501a7223e3a6e2a0e9b9383a661d2f03a56a664744c3a1ee1a426dc0e9390e938748c3a3ece3a361d1700e898743c58f220742c9c1d0714740c39fe09b300e7daa028629522fb15352771287693e906fed54de93e14126039ee2a1df9eec13b0a39e61cef2097c6aa496269b91ceb27a0c9dcc84d79081ce726c7789f0425527,0x81bea3a9643a2efee42e4c04e5a3fcff1d8703b0e1d83263afe1d7b0ebb8172935f075cc9c271c0eb781d6f0eb58a3ace1d470ea18270c128c950758c9c073adcd4810d953e4cef4c9bc8727433fe48137e0a47c5501d5f0841ee3ab643ab61d570ea9b38ea78752c59124751c3a86e8a7fd909bb201a747db103a7e4e1474ed,0x8ef38778d1f82f63bbe0776c3b561da703b1697c753c8746c13a6402d61189d7c775c51dd3276a663f8ec58773c0ee58771c51dc35476fc3b76016b0edb81db70ed9931daf21723b561da73cf2139e02e47f1da30ecf81d9b27102c52d91fd0a3f9bfb69e538ecb8764c8763c864ac723b16d7e3f8ec58a3af61d771bb9b2f44,0xd830eb5874bd9c277c008780df4eef1e0f34f23c5e02d4043c0f15908df078ac5fa3be3c3e1e1b0f13939b84be99bd54754c8747c04ed9df4e3c4628f1183024783d1c787c3c3649f1e171eebbc784c9cdf1e0f0eed876bc3b1e1d7f34b2f34b5323c161e070f01877fc3bf6371d670e95b383bee1df303bde1deb1bea13ae77,0xeb78756c3a6e1d276a53c2cf3b3dacff33ec288cd8ec03ec3c9628f25878dc3c66412f8d24a1d57263a4609e721039ce4f8ef043c8e2a93a1cf3024bd10a94b654e958650590a682917f5217462813c62808792139be3bcc0948790c297c78fc6e26c37e7ac7010f0f1d878ec39de2dd43c6e1e3314c091e0f0eef876cc3b261,0x885edb106e21db66be163d0e04678f418286f2d50ff1e7f1af83cf62851d83cae03e873dc54549099299de2937169d2174e10ec79dc155bca0f39957079bd501c327669f282941e6b6783cce283cc6f603cbe0070c14a671e5b08795ceea8070c233c794c1d9ca0793c5455b1d91f0792c3c761e2b0f11876dc3b0e73248de50,0x8405108976b04bbda391e19cf0a5b78f5f81ebb0f5b87acd2f8f578dc9065de7c0cf6122106f2bfb485d7b38ef1eab0f538044cd8edde0f5187a7c0f4d87a5decdf829ec640df507a4c3d1e01133bdb33c7a2c3cf6338f279d808987609f6c37f61bca9d94854fa778152603cb64ef3c8b85283d164dd]) (by decide+kernel)
def stop_d_8:=(((stopd8_0++(stopd8_1++stopd8_2))++((stopd8_3++stopd8_4)++(stopd8_5++stopd8_6)))++((stopd8_7++(stopd8_8++stopd8_9))++((stopd8_10++stopd8_11)++(stopd8_12++stopd8_13))))
theorem stop_l_8:stopL8 stop_d_8:=(LA (LA (LA stopl8_0 (LA stopl8_1 stopl8_2)) (LA (LA stopl8_3 stopl8_4) (LA stopl8_5 stopl8_6))) (LA (LA stopl8_7 (LA stopl8_8 stopl8_9)) (LA (LA stopl8_10 stopl8_11) (LA stopl8_12 stopl8_13))))
def stop_x_8:=toC256 stop_d_8
abbrev stopL9:=LevelN true stop_T 9
theorem stopg9 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 8 188 0x3ffffffffff 0x40000000000 (ofL [0x40000000001,0x1000000,0x1000000000040,0x40000000,0x40000000001000,0x1000000000,0x40000,0x40000000001,0x1000000,0x1000000000040,0x40000000,0x40000000001000,0x1000000000,0x40000,0x40000000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffff]) stop_PM stop_QM stop_C16 stop_x_8 Wp hs=true):stopL9 Wp:=levelStep_fast (nx:=stop_x_8) hs stop_cfg stop_l_8 rfl h
def stopd9_0:=stops 32 [0x40702c1580201aa0304c260482c00a90f84a1a00815044120041818057c281c007580ef1001e027e0c01073f807d]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_0:stopL9 stopd9_0:=stopg9 (stoph 1234 191 [0x6516c1285949f5ff44104a36c8f8d5dc104f74465bc2c9fd3164411a66f18c102c7e88c8f885dbddc4118848b885b06a93b96f1ef4ae92d704104dc6d91fa8db0b11dcb7853488230de51191f185a1041016c1072fa096912de97a12522ee208d342ab82086a3b88c8f885844c9aedbc46318c6318c71f18c6318f3f46318c63,0x648e867e840483b8b647d1741816323a083c9d063b7881c8d49291a2d20a141efc498d70647c42cb78bb8c60c288ca2d82523eab8208284aee2845a53da923a25bd079ec7cf990418d030f7e6e9885d9ef2e88c8f874496f177128cad8a5f29502a8ee27b3a2323e5bc43824b1288c8f8d04be6e25bc13b98ba58823185122e2,0x41d85d03fac5d11dc412764c1946dc8aac896208c37042c4647c53a515eb7e9508ee694dbc411a043df9ba643b47beba4cc99d22af2247c42cb78bb83060dd8c18c62de917122fa53097716c8fc2e8302c747404869076f13f94ddaa532253247d09bca30b1288ec4283296fae20975dcb09046318c63046331a0843a7fa2deb,0x4c4774466de020a104216f10f5876774e1d468c9e7298392820826e2ade85b0b2fd23e2d8ee6f48bec82518209fa30a21682174c9d2164a99cf223b91fb7820c630a312e204596f73db7d0bf3a1ef2bac820820a14fdf12de162d8ee6448b748a106085fda3d370d39476c88c8f96f11dcb10fe2323e31a0104040a2856a4b6f,0xca2d294489a4c7dce910462065a17e824eb62fe979749290a5b48984b852ade3d7d3f45b0b7bd1b1929d16c7741241b792810a2206595d43b2264dd343652791aa9123e304b182ef6f2de05ba0ca8455d0b11d891fc106b5722336b96f5dd7bd03ba47711dfbe91fc9e93764ff9119966e4411a66e3668d1c891f10b54bbd3a5,0xc45d179e46bbadfb17b33b4faaef74774f4829447cf0e8c631dbc48f925a4ae92da4d39779b9276c9f125a11284c88ddc50c9145a52394ca544954246f8c8205412f88b3d447ca2be51cd2260323e5bc63b960c60318c6734bf52f5675ef54aecbee2eadfda3d18ede3cfbefa4949372534a4d393964b3b6446ee278c89f5283,0xe63f0d489451ac3a56c52fa081945cc9af2143f644aa535da4872444f96f18ee588194e95ea16761f561ee8eae5dfbd452495b2534e4f1929f3285c8934a732a34aab2b3cae52fdc960cdf5fd50ac92e93e8240c83b78307714965dbe723e72029df762cd1296f12e15311dc4a23b31a477cec916592c4146ab44af40e74ef50,0xd121d29d3fd4bd04658c7e8d3eddeeaef1e84048c76f121e497927e4af92e24bf93564dd942377143a4511947652494ae53f953255b95b645d]) (by decide+kernel)
def stopd9_1:=stops 1 [0x1a7f]
set_option maxHeartbeats 0 in
theorem stopl9_1:stopL9 stopd9_1:=stopg9 (stoph 56 341 [0x270c04c18092f010c601fac03bf81cfc0e3e06df035d8a0c4e15a47a63a7facfb03b3fb87a03fc270d1f09e704f180b09df045180276c0f660275c13a6b78139e09cb03b84e385d8ff]) (by decide+kernel)
def stop_d_9:=(stopd9_0++stopd9_1)
theorem stop_l_9:stopL9 stop_d_9:=(LA stopl9_0 stopl9_1)
def stop_x_9:=toC256 stop_d_9
def stop_d_10:=stops 1 [0x1ff]
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nx:=stop_x_9) (stoph 19 191 [0x2318c6318c6318e3e318c63b7d]) stop_cfg stop_l_9 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L:LowN true stop_R stop_T 11:=lowSearch stop_B stop_l_10 (by decide+kernel)

def T_raw : Nat := 67497711693201408
def wit : Circuit := ⟨[⟨.and,[0,4]⟩,⟨.or,[3,2]⟩,⟨.and,[6,2]⟩,⟨.and,[5,4]⟩,⟨.not,[7]⟩,⟨.and,[9,3]⟩,⟨.not,[11]⟩,⟨.and,[7,6]⟩,⟨.or,[5,13]⟩,⟨.or,[8,10]⟩,⟨.or,[1,15]⟩,⟨.and,[16,12]⟩,⟨.and,[17,14]⟩],18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 32) (p1 := 36) (p2 := 38) (p3 := 62) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127515__k13

theorem PEqualNP.Outside.V_meta_127515__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67497711693201408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67497711693201408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127515__k13.upper, PEqualNP.Outside.V_meta_127515__k13.lower⟩
