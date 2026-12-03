import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128118__k14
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
def g_bank:List (List Nat):=toC16 [0xffff000000000000,0xfafafafafafafafa,0xfaf0faf0faf0faf0,0xc8c8c8c8c8c8c8c8,0xcccccccc00000000,0xcccccccccccc,0xcccc0000cccc0000,0xfff0fff0fff0fff0,0xaa00aa00aa00aa,0xcc00cc00cc00cc,0xaa00aa00aa00aa00,0xffaaffaaffaaffaa,0xf000f000f000f00,0xaaaaaaaa,0xc8c0c8c0c8c0c8c0,0xc0c0c0c0c0c0c0c,0xffffffffaaaaaaaa,0xff00ff00000000,0x8888888888888888,0xffccffccffccffcc,0xff00ff0000000000,0xf0f0f0f00000000,0x3333333300000000,0xff00ff00,0xa0a0a0a0a0a0a0a,0xffccffccff00ff00,0xff33ff3300000000,0xffffffffff00ff00,0x5555555500000000,0xfa00fa00fa00fa00,0xcccccccc,0xfff0fff0fff0,0x5500550055005500,0xcccc000000000000,0xcc00cc00cc00cc00,0x33003300ff00ff00,0x2222222222222222,0xaaaaaaaa00000000,0xffaaffaa,0xffffffffaa00aa00,0xfaf0faf000000000,0xffc8ffc8ffc8ffc8,0x3737373700000000,0x3232323232323232,0xfffffffff0f0f0f0,0x55ff55ff00000000,0x4444444444444444,0xfafa0000fafa0000,0xccc0ccc0ccc0ccc0,0xf0c0f0c0f0c0f0c,0xc8c80000c8c80000,0xfafafafafafa,0xfff0fff000000000,0x3300330033003300,0xff88ff88ff88ff88,0xffffffff00cc00cc,0xf2f2f2f2f2f2f2f2,0xffccffcc00000000,0xfafafafa,0xfafafafa00000000,0x7777777700000000,0xfa00fa00fa00fa,0xfaf00000faf00000,0x22222222aaaaaaaa,0xfff0fff0,0xfcfcfcfcfcfcfcfc,0xaa00aa00aaaaaaaa,0xc8c8c8c8c8c8,0xfaf0faf0faf0,0xfaf2faf2faf2faf2,0xaaaa0000aaaa0000,0xeeeeeeeeeeeeeeee,0xff00ff00ffaaffaa,0xff33ff33ff00ff00,0xaa22aa22aa22aa22,0x373f373f00000000,0xffffffffcccccccc,0x5555000055550000,0xffaaffaa00000000,0x44cc44cc44cc44cc,0xaaaaaaaaffaaffaa,0xff22ff22ff22ff22,0x3333ffff00000000,0x3700370037003700,0xc8c0c8c000000000,0xc8c0c8c0c8c0,0xffffffff88888888,0xaa00aa00ff00ff00,0xfac8fac8fac8fac8,0xcc88cc88cc88cc88,0x88888888aaaaaaaa,0xc0c0c0c00000000,0xcccccccc88888888,0xccccccccc0c0c0c0,0xf0f0f0f0c0c0c0c,0x55aa55aa55aa55aa,0xff00ffff00ff00,0xeeeeeeeeaaaaaaaa,0xcccccccc00cc00cc,0xfcf0fcf0fcf0fcf0,0xeecceecceecceecc,0xc8c00000c8c00000,0xc0ccc0ccc0ccc0cc,0xccffccff00000000,0xc000c000c000c,0xf0f0f0f0fff0fff0,0xaaa0aaa0aaa0aaa0,0xfff00000fff00000,0x50f050f00000000,0xff00ff00aa00aa00,0xf0f0f0f0a0a0a0a,0x32323232fafafafa,0xffccffccffcc,0xf0f0f0f0fafafafa,0xafafafafaaaaaaaa,0xffaaffaaaaaaaaaa,0xfff3fff300000000,0xeecceeccaa00aa00,0xcc00cccccccccc,0x5550555055505550,0xdddddddd00000000,0xaaeeaaeeaaeeaaee,0xfaf0323032303230,0xffff222222222222,0xfa32fa32fa32fa32,0xfaf0faf0,0x33223322ffaaffaa,0xcc00cc00000000,0xa000a000a000a,0xf080f080f080f08,0xcccccccccc00cc00,0xff44ff44ff44ff44,0xf0faf0faf0faf0fa,0xaa88aa88aa88aa88,0x222a222a222a222a,0x55555555aaaaaaaa,0xffffffff000c000c,0xf8f8f8f8f8f8f8f8,0xffa0ffa0ffa0ffa0,0xccc0ccc0ccc0,0xcccc040c040c040c,0x7700770077007700,0xc8c8c8c800000000,0xfcfcfcfc00000000,0xf000f00000000,0xeeaaeeaaeeaaeeaa,0xfafa323232323232,0xfff0fff0f0f0f0f0,0xffff330033003300,0xaaffaaffaaaaaaaa,0xffff000055550000,0x5544554455445544,0xff000000ff0000,0xff33ff33aa22aa22,0xff32ff32ff32ff32,0xff00ff0055005500,0xaa00aaaaaaaaaa,0x88888888cccccccc,0xfcfcfcfcf0f0f0f0,0xff55ff55ff00ff00,0xf000f000ff00ff00,0x50f050f050f050f0,0xfcfc0000fcfc0000,0x808080808080808,0x33333333cccccccc,0xc0c0c0c0cccccccc,0xffff000033330000,0xa0a0a0a0a0a0a0a0,0xf0a0f0a0f0a0f0a,0x22aa22aa22aa22aa,0xf0fcf0fcf0fcf0fc,0xff00ff00cc00cc,0xc8ffc8ffc8c8c8c8,0x33303330fff0fff0,0xf0f0f0f0f000f00,0xffff0000f0f00000,0xffff000000ff0000,0xaaaaaaaa00aa00aa,0xcccccccc44444444,0xeaeaeaeaeaeaeaea,0x5500ff005500ff00,0xffaaff00ffaaff00,0xafaaafaaafaaafaa,0xfffafffafffafffa,0xa0aaa0aaa0aaa0aa,0xfaf2faf200000000,0xc0c0c0c0c0c,0x3230323032303230,0xffc0ffc0ffc0ffc0,0xbb00bb00bb00bb00,0xffffffffc8c8c8c8,0xc8c8c8c8fafafafa,0xfafafafaf0f0f0f0,0xff0fff0fff00ff00,0xff55ff5500000000,0xf0fff0ff00000000,0xcc00cc00cccccccc,0xff00ff0088008800,0xff00ff00aaaaaaaa,0xfcfcfcfcfcfc,0xc8c0c8c0faf0faf0,0x3330333033303330,0x88008800880088,0xeeeeeeee00000000,0xff00ff00aa00aa,0xfa00fa00fafafafa,0xf3f3f3f300000000,0x4444444400000000,0xffff0000aaaa0000,0xf0fff0fff0f0f0f0,0xaaaaaaaaaa00aa00,0x5454545454545454,0xffffaaaaffffaaaa,0x3230faf0faf0faf0,0xcc00ccaaeeaaee,0xff37ff37ff00ff00,0xfac8fac8fa00fa00,0x5555555500440044,0xff88ff8888888888,0xeeeeeeeeeeee,0xfffafffa00000000,0xeeeeeeee,0x33ff33ff00000000,0xff00ff00ffccffcc,0xffffffff00aa00aa,0x88cc88cc88cc88cc,0xcc00cc0000000000,0x88888888ff88ff88,0x33cc33cc33cc33cc,0xccc8ccc8ccc8ccc8,0xbb00bb00ff00ff00,0x500050005000500,0xffaaffaaff00ff00,0x8888888800000000,0xaaaa0000aaaa,0xf0f00000f0f0000,0xcccc0000cccc,0xffffff00ffffff00,0xffc8ffc8ffc8,0x5ff05ff00000000,0x40c040c040c040c,0xcceeccee00aa00aa,0xf0f0fcfcfcfcfcfc,0xcc00cc00cc00,0xffbbffbbaaaaaaaa,0xff44ff44ff00ff00,0xc800c800c800c8,0xf3f3f3f3f0f0f0f0,0xaaaaaaaa22222222,0x5555555555005500,0xf000f0000000000,0xff00ff0033003300,0x4c4c4c4c4c4c4c4c,0xaaffaaaaaaffaaaa,0xf5f0f5f0f5f0f5f0,0x373fffff00000000,0xddd0ddd0ddd0ddd0,0xcccc000c000c000c,0x3737ffff00000000,0xffc8ffc8c8c8c8c8,0xffffffffc8c0c8c0,0xa000aaaaaaaaa,0x22222222ff22ff22,0xcdcdcdcd00000000,0xfaf0faf0c8c0c8c0,0xffccffccffc0ffc0,0x444444444444,0xff00330033003300,0xfff0fff0faf0faf0,0xffccffccff88ff88,0x88aa88aa00aa00aa,0xf000ffff0fff0,0xf3f0f3f0fff0fff0,0xffffffff0a0a0a0a,0xffccffcc,0x3322332233223322,0xcc44cc44cc44cc44,0xcc00cc00cc,0xf2f2f2f2fafafafa,0xfffffffffff0fff0,0xa0a0a0a0aaaaaaaa,0xffff0000ff000000,0x505050500000000,0xf4f4f4f4f4f4f4f4,0xeeeeaaaaeeeeaaaa,0xee00ee00ee00ee,0x372a372a372a372a,0xc8c0c8c0cccccccc,0xffc8ffc800000000,0x3232fafa3232fafa,0x3330fff0fff0fff0,0xeecceecc00000000,0xcccccccc88008800,0xccccccccc8c0c8c0,0xbbbbbbbbaaaaaaaa,0xffcc000000000000,0xfffafffa,0xfff0000000000000,0x888888888888,0xffffffff22222222,0xcccccccc04040404,0xf3f0f3f0f3f0f3f0,0xc8ccc8ccc8ccc8cc,0xaa00aa00000000,0x55005500ff00ff00,0x55dd55dd00cc00cc,0xfffcfffcfffcfffc,0xaaaaaaaaeeeeeeee,0xbbbbbbbb00000000,0x44444444cccccccc,0xff0aff0aff0aff0a,0x88aa88aa88aa88aa,0xf300f300f300f300,0xfac8fac8fac8,0xffcc33cc33cc33cc,0xccccccccaaaaaaaa,0xc800c8fafafafa,0x44cc44cc44cc,0x44cc44cc00000000,0xaaaaeeeeeeeeeeee,0xddccddcc55005500,0xffccffccaa88aa88,0xcccc000088880000,0x33cc33ccff00ff00,0xaa88aa88aa00aa00,0xccccccccccc0ccc0,0xf8f0f8f0f8f0f8f0,0xff88ff8800000000,0xff88ff88,0x404040404040404,0xff0cff0cff0cff0c,0xc8c8c8c8cccccccc,0xff05ff05ff00ff00,0xa000a000a000a00,0xcfcccfcccfcccfcc,0xaaaaaaaa88888888,0xff00ff00f000f000,0x44004400440044,0xa0a0a0a00000000,0xf5f5f5f500000000,0xc000c000c000c00,0xf5f5f5f5f0f0f0f0,0xf0f0f0f0fcfcfcfc,0x5555555550505050,0xecececececececec,0xfefeaaaafefeaaaa,0xf0f00000f0f00000,0xeac8eac8eac8eac8,0x40ccccccccccccc,0xcdcf050f00000000,0xf0f0f0f08080808,0xc8c8c8c8ffc8ffc8,0xffff323232323232,0xfeccfeccfa00fa00,0xffc80000ffc80000,0xeecceecceecc,0x32303230faf0faf0,0xfaf0000000000000,0x55aa55aa00000000,0xff55ff55aa00aa00,0xf2f0f2f0faf0faf0,0xbb33bb33aa00aa00,0xaa00aaffaaffaa,0xcccccccc00880088,0xfff0fff0aaa0aaa0,0xffccffcc00cc00cc,0xbbaabbaaffaaffaa,0xcfcccfcc0f000f00,0x3333333330303030,0xe0e0e0e0e0e0e0e,0x4cc04cc04cc04cc,0xfa00fa00ff00ff00,0xf500f500f500f500,0xfaf0faf0f0f0f0f0,0xccff000000000000,0xcc88cc8800000000,0xcccc0000c0c00000,0x7733773300000000,0x3330fff03330fff0,0xff22ff22ffaaffaa,0xf0c0f0c0f000f00,0xcccccccc000c000c,0x3f333f3300000000,0xccccccccffccffcc,0x22222222aa22aa22,0xffffffff44444444,0x55005500000000,0xffffffff33003300,0xaaaaaaaaa0a0a0a0,0xff00ff00f000f0,0x5050505050505050,0xa8a8a8a8a8a8a8a8,0x4444cccc4444cccc,0xfcf00000fcf00000,0x6666666666666666,0xbbaabbaabbaabbaa,0xff000000ff000000,0xf000f000f000f000,0x5f5f00005f5f0000,0xbf37bf37aa00aa00,0x3700370037223722,0xff37ff37fa00fa00,0xfffffffffac8fac8,0x555055505550,0x40c040c00000000,0x50fffff00000000,0xfbf3333300000000,0xfaf2faf2faf2,0xffff000088880000,0xfff2fff2,0xc8c8c8c8eaeaeaea,0xffff000c000c000c,0xfac80000fac80000,0xfa32fa32fa00fa00,0xfb33fb33fa00fa00,0xf7f7f7f7f0f0f0f0,0xffffffffaa22aa22,0xffff000a000a000a,0xaa00eecceecceecc,0xcccccccc040c040c,0xfafafafaaaaaaaaa,0xcdcfcdcf00000000,0x3230faf03230faf0,0xe0c0e0c0a000a00,0x880088ffaaffaa,0xcc88cc88cc88,0xaaaaaaaaff00ff00,0xf0c0f0c0f080f08,0xffccffcc55445544,0x3332333233323332,0x3333333333303330,0xffff0000000f0000,0xcccc000000cc0000,0x88008800ff00ff00,0x8f8f8f8f88888888,0xff88ff88ff00ff00,0xff77ff77ff00ff00,0xcc88cc8888888888,0xfff2fff2fff2fff2,0xff22ff2200000000,0xdddd000000000000,0xffddffddff00ff00,0x33003300bbaabbaa,0xff00ff00fffafffa,0xccccccccc8c8c8c8,0xfcfcfcfc,0xffffffff0c0c0c0c,0xfffffffffaf0faf0,0x5555555544444444,0x3333333322222222,0xf000f000f0a0f0a,0xf000f00afaaafaa,0xfcfc000000000000,0xfffcfffcff00ff00,0xff0cff0cff00ff00,0xfcf0fcf00cc00cc,0xff33ff3300cc00cc,0xff00ffccffccffcc,0xfaf0faf0fafafafa,0x66666666aaaaaaaa,0xee00ee00aa00aa,0xfffcfffcfff0fff0,0xf000f000c000c,0xaa00aa00ee00ee,0x88888888cc88cc88,0xafaaafaa00000000,0xf0f0f0f000c000c,0x222222222a2a2a2a,0xffffffff0f000f00,0xcccccccceeeeeeee,0xc4c4c4c4c4c4c4c4,0xaaffaaff00000000,0xffffffffcc00cc00,0xcc00cc,0x3030303030303030,0xc0c0c0c0c0c0c0c0,0x5544ffcc5544ffcc,0xeeaacc00eeaacc00,0xe0e0a0a0e0e0a0a,0x5450545054505450,0xa8a0a8a0a8a0a8a0,0xdd88dd88dd88dd88,0xee44ee44ee44ee44,0x55ff000055ff0000,0xffccff00ffccff00,0xff00ffaaff00ffaa,0xff54ff54ff54ff54,0xff000000ff00,0xf0f0a0a0f0f0a0a,0xfc00fc00fc00fc,0xf0f0fcfcf0f0fcfc,0x3333000033330000,0xfffff0f0fffff0f0,0x3030f0f03030f0f0,0x3300ff003300ff00,0xffffa0a0ffffa0a0,0xf0f00000f0f0,0xa2a2a2a2a2a2a2a2,0xeee0eee0eee0,0xc8c0c8c0fff0fff0,0xf0f0faf0faf0faf0,0x50a050affaaffaa,0x3230323000000000,0xffccffcc05040504,0x320032fafafafa,0xcc00ccfafefafe,0xff37ff3700000000,0xffc8ffc8ff00ff00,0xc800c800c8c8c8c8,0xfaf0faf032303230,0xc8c0c8c0,0xfbf3fbf300000000,0x40ccccc040ccccc,0x55cc55cc55cc55cc,0xaaccaaccaaccaacc,0xffff332233223322,0x7733773355005500,0xffccffccff44ff44,0xfaf20000faf20000,0xfff0333033303330,0xcccf000f00000000,0x3f333f330f000f00,0x7777777770707070,0xff77ff7700000000,0xdddddddd88888888,0x8f888f888f888f88,0xffbbffbb00000000,0xfbf0fbf0fbf0fbf0,0x3333ffff2222aaaa,0x33333333aaaaaaaa,0xcccc0000eeeeaaaa,0x3737373737003700,0xfa00fa00000000,0xfa00fafafafafa,0x88008800cccccccc,0xaa00aa00eecceecc,0x55ff55ff00aa00aa,0xcccccccc00440044,0x33aa33aaffaaffaa,0xcceeccee00000000,0xf300f300ff00ff00,0xccff000000ff0000,0xddccddccddccddcc,0xff33ff33ff22ff22,0xcc00cc44cc44cc,0x504050405040504,0x44cc44cc00cc00cc,0xddddddddcccccccc,0xfaf0faf0fff0fff0,0xaaa0aaa0fff0fff0,0x55dd55dd00000000,0xcc00ccff00ff00,0xaaaa222222222222,0xf0faf0fafafafafa,0xee00ee00aa00aa00,0xaa22aa22aaaaaaaa,0xfff0fff0ccc0ccc0,0x33333333ff00ff00,0xccccc000ccccc,0xffffffffc0ccc0cc,0xcccc0c0ccccc,0xffccffcccccccccc,0xcccc00cccccc,0x3333333333003300,0x88888888aa88aa88,0x8800880088008800,0xf000f00,0xdd00dd00dd00dd00,0x4400440044004400,0xfffffffffafafafa,0xaa00aa0000000000,0xff00ff00cc00cc00,0x5500550000000000,0xffffffff55005500,0xcfcfcfcfcccccccc,0xcc00cc00ff00ff00,0xb0b0b0b0b0b0b0b0,0x2a2a2a2a2a2a2a2a,0xee00eeeeee00eeee,0xddccffccddccffcc,0x5450fcf05450fcf0,0x5544000055440000,0xeeaa0000eeaa0000,0xaabb0000aabb0000,0xfffcff00fffcff00,0xeeee0000eeee0000,0xffffaa00ffffaa00,0xfca8fca8fca8fca8,0xfc54fc54fc54fc54,0xaaff0000aaff0000,0xff00aa00ff00aa,0xeeeecccceeeecccc,0xafafaaaaafafaaaa,0xaaafaaaaaaafaaaa,0xfafaf0f0fafaf0f0,0xf0f0fafaf0f0fafa,0xf5f5f0f0f5f5f0f0,0x33ff000033ff0000,0x2222aaaa2222aaaa,0xfcfcf0f0fcfcf0f0,0xaaaa2222aaaa2222,0xaaaaa0a0aaaaa0a0,0xff00f000ff00f0,0xa0a0aaaaa0a0aaaa,0xf0f0f000f0f0f00,0xaa00aaaaaa00aaaa,0xf0fff0f0f0fff0f0,0xccc0ccc0ccc0ccc,0xf00ff000f00ff00,0xcc0ccc0ccc0ccc0c,0xf000f000f000f0,0xffa0ffaaffa0ffaa,0x500cdc0cdc0cdc0,0xddd0ddd0ddd0,0xcdffcdffc8c8c8c8,0x22aa22aa00aa00aa,0xf8f0f8f0fff0fff0,0xccce000a000a000a,0x373f373f22002200,0xffcc050c050c050c,0x3333fbf3faf0faf0,0x222a222aaaaaaaaa,0x37003700ff00ff00,0x40ccccc00000000,0xfaf2323232323232,0xfafafaf2faf2faf2,0xff88ff8800880088,0x88888888ffaaffaa,0xfff2fff2fff2,0xc0c0c0c0a0a0a0a,0xffc8ffc805000500,0xc8ffc8ff00000000,0xff00ff00c800c8,0xc8c80000ffff0000,0xc800c800ff00ff00,0xfcf0fcf0fcf0,0x323232323232,0xc8fac8fa00fa00fa,0x3232fafafafafafa,0xaaa0aaa0aaa0,0xfa00fa00fa00,0xfa00fa00fa,0xffff323032303230,0xc8c00000faf00000,0xccccfefcfefcfefc,0x323032303230,0x50c050c050c050c,0x40c040ccccccccc,0x50f050f040c040c,0x3333333332303230,0xff33ff33aa00aa00,0xaa00aa00ffaaffaa,0x55ff55ff00cc00cc,0x55aa55aa,0xeecc0000aa000000,0xae0cae0caa00aa00,0xffaa332233223322,0xaa00aaff00ff00,0xffbbffbb00aa00aa,0xc0e0c0e000a000a,0x3300ffccff00ff00,0xf000f00aaaaaaaa,0xaa22aa22ff00ff00,0xffffffff0a080a08,0xffff0000000c0000,0xaaaaeeaaeeaaeeaa,0xfafaf2f2f2f2f2f2,0xffaabbaabbaabbaa,0xfef0fef0faf0faf0,0xfaf8faf8faf0faf0,0xff88ff88aaaaaaaa,0x555a555a555a555a,0x333c333c333c333c,0xfff3333300000000,0xaaaafffafffafffa,0xaf00af00aaaaaaaa,0xf2f2f2f2faf2faf2,0xfff8fff8fff8fff8,0xff08ff08ff08ff08,0xf7f7f7f700000000,0x77ff77ff00000000,0xf7f0f7f0f7f0f7f0,0x7722772277227722,0x7770777077707770,0xff88ff88f888f888,0xf888f888ff88ff88,0x7777777777007700,0x88ff88ff88888888,0x44ee44ee44ee44ee,0xe000e000e000e,0xfef0fef0fef0fef0,0xf0fef0fef0fef0fe,0xeee0eee0eee0eee0,0xe0eee0eee0eee0ee,0xfff2fff200000000,0xd000d000d000d00,0xf020f020f020f02,0xff22ff22,0xfdf0fdf0fdf0fdf0,0x22002200ff00ff00,0x2f222f222f222f22,0xccccccccc0ccc0cc,0xdddddddddd00dd00,0xfff4fff4fff4fff4,0xff04ff04ff04ff04,0xf040f040f040f04,0xbbb0bbb0bbb0bbb0,0x4f444f444f444f44,0xff44ff4444444444,0x44ff44ff44444444,0xfa50fa50fa50fa50,0xc0c0c0c0e0e0e0e,0xfafafafafa00fa00,0x37003700000000,0xcdcd0000cdcd0000,0x32fa32fa32fa32fa,0xfa32fa32fafafafa,0xc8fac8fac8fac8fa,0xfffa000000000000,0xfffafffafffa,0xccc0ccc0c0c0c0c0,0xffc4ffc4ffc4ffc4,0xf5fff5ff00000000,0xfff5fff5ff00ff00,0x20202020a0a0a0a,0xeecceecc,0x44cc44cc,0xffff0000aa000000,0xfefcfefcfefcfefc,0x22002200aa00aa00,0x55ff55ff44cc44cc,0x55ff55ff55005500,0x33aa33aa33aa33aa,0xccaaccaaccaaccaa,0xccddccdd00000000,0xcc88cc88cccccccc,0xf3f2f3f2fffafffa,0xcc88cc88ffaaffaa,0x22002200aa00aa,0xff55ff55cc44cc44,0x33bb33bb00aa00aa,0xd0c0d0c0d0c0d0c,0x8888888844444444,0x33ff33ff22aa22aa,0xccffccff88aa88aa,0x3300330077007700,0xf000f000a000a,0xf0fff0ffa0aaa0aa,0xf0fff0fff0faf0fa,0xf000f0005000500,0xfff0fff0fffafffa,0xfff0fff0f5f0f5f0,0xcc00cc00eeaaeeaa,0xfff0fff055505550,0xdd00dd00cc00cc,0xfff5fff5fff0fff0,0xf050f050f000f00,0xdd55dd55cc00cc00,0x5f555f550f000f00,0xffa8ffa8ffa8ffa8,0x2020202aaaaaaaa,0x3000300ff00ff00,0xae00ae00ae00ae,0xffa2ffa2ffa2ffa2,0xfff30000fff30000,0xfff3000000000000,0xfff3fff3ff00ff00,0xf2faf2faf2faf2fa,0xccffccffcc00cc00,0xfaf8faf8faf8faf8,0x5577557700000000,0xa080a080a080a08,0x220022aaaaaaaa,0xff77ff7700440044,0xffff000000cc0000,0x880088aaaaaaaa,0xf8faf8faf8faf8fa,0x22002200aaaaaaaa,0x77007700ff00ff00,0xbb88bb88ff00ff00,0xe0e0e0e0a0a0a0a,0xdd00dd0055005500,0x30003000f000f00,0xaeaeaeaeaaaaaaaa,0xa2a2a2a2aaaaaaaa,0x22aa22aaaaaaaaaa,0xcccf0000000f0000,0xff55ff55ff44ff44,0xf0fff0ffc0ccc0cc,0xf000f000c000c00,0xfff0fff0fcf0fcf0,0xf0fff0fff0fcf0fc,0xaa00aa00ee00ee00,0xaa00aa00aa88aa88,0xaa00aa88aa88aa,0xbb00bb00aa00aa,0xf8f8f8f8fafafafa,0xff88ff88ffaaffaa,0xfff3fff3fff0fff0,0xf030f030f000f00,0xfcf0fcf0fff0fff0,0xccc0ccc0fff0fff0,0xfffcfffc00000000,0xcccfcccf00000000,0xfffff00000000,0xafaaafaa,0xff55ff55ff50ff50,0x330033003f003f00,0x888888888a8a8a8a,0xff33ff33ff30ff30,0xaf00af00aa00aa,0xffa0ffa0ffaaffaa,0xaa88aa8888888888,0xcc00cccc00cc00,0xcc00cc0000cc00cc,0xaa00aaaa00aa00,0x707070700000000,0x88888888,0x8888888800880088,0xee00ee00ee00ee00,0xd0d0d0d00000000,0x44ff44ff00000000,0xaa00aa,0xfff5fff500000000,0xf0f0f0f0faf0faf0,0xcccccccccc88cc88,0xcceecceecceeccee,0xcc44cc4400000000,0x880088cccccccc,0xcc00cc00880088,0xc0c0c0c04040404,0x88008800cc00cc,0xfc00fc00fc00fc00,0xaeaeaeaeaeaeaeae,0xeeaaeeaa00000000,0xf0c0f0c00000000,0xcc00ccffccffcc,0xf030f0300000000,0xfff3fff3f0f0f0f0,0xff33ff33f030f030,0xffcc0000ff000000,0xccc0ccc000000000,0xccccccccff00ff00,0xfff0fff033303330,0xc000ccccccccc,0x2a222a222a222a22,0xa000a00aaaaaaaa,0x8c8c8c8c88888888,0x303030300000000,0xccc0ccc00cc00cc,0xccffccffcccccccc,0x33003300000000,0xc0c0c0c,0xd0d0d0d0d0d0d0d0,0x302ffaa0302ffaa,0xfcfe00aafcfe00aa,0xa8a00000a8a00000,0x5450000054500000,0xa8a0fcf0a8a0fcf0,0x5554550055545500,0xa8fca8a8a8fca8a8,0xfeaafefefeaafefe,0x575f0000575f0000,0xabaf0000abaf0000,0xfefaaaaafefaaaaa,0x20aaaaa020aaaaa,0xeeee4444eeee4444,0xeeeeee00eeeeee00,0x22ff222222ff2222,0xfffa0000fffa0000,0xfffaff00fffaff00,0xff0aff00ff0aff00,0xcece0a0acece0a0a,0xaff0a0a0aff0a0a,0xeeccaa00eeccaa00,0x5500ffaa5500ffaa,0xddcc5500ddcc5500,0x5500ddcc5500ddcc,0x88cc00cc88cc00cc,0x5555aaaa5555aaaa,0x5454fcfc5454fcfc,0xaaee00ccaaee00cc,0x5550fff05550fff0,0xfcfca8a8fcfca8a8,0xfcfc5454fcfc5454,0x54005400540054,0x5454000054540000,0xabab0000abab0000,0x202aaaa0202aaaa,0xfcfcfc00fcfcfc00,0xfc00fcfcfc00fcfc,0x1155000011550000,0xeeffaaaaeeffaaaa,0xfefefafafefefafa,0xee00aa00ee00aa00,0x1100550011005500,0x5544550055445500,0x5500554455005544,0x5550000055500000,0xaaaf0000aaaf0000,0xaaa0aaaaaaa0aaaa,0xfaffaaaafaffaaaa,0x2233222222332222,0xa0f0a0a0a0f0a0a,0x7777000077770000,0xdddd0000dddd0000,0xbbbb0000bbbb0000,0x505000005050000,0xa0a00000a0a0000,0xf5f50000f5f50000,0xffaa0000ffaa0000,0x55000000550000,0xaa000000aa0000,0xff550000ff550000,0xff55ff00ff55ff00,0xfcfc0000fcfc,0xffcc0000ffcc0000,0xff330000ff330000,0xccff0000ccff0000,0xaaaa8888aaaa8888,0x5555444455554444,0xff00cc00ff00cc,0xaaaaeeeeaaaaeeee,0xff00ffccff00ffcc,0xbbbbaaaabbbbaaaa,0x8888aaaa8888aaaa,0xff33ff00ff33ff00,0xf0000000f0000,0xf0ff0000f0ff0000,0x5555505055555050,0xff0fff00ff0fff00,0xffaaaaaaffaaaaaa,0xaaaaaa00aaaaaa,0xfff0f0f0fff0f0f0,0xaaaaaa00aaaaaa00,0x5555550055555500,0xaaaaffaaaaaaffaa,0xaaaa00aaaaaa00aa,0xf0f0fff0f0f0fff0,0xffffccccffffcccc,0xcff0c0c0cff0c0c,0xfcf0cc00fcf0cc00,0xc00cc000c00cc00,0xcf000f00cf000f00,0xfcccf000fcccf000,0xccfc00f0ccfc00f0,0xf3003300f3003300,0xc0cc00ccc0cc00cc,0xc000c000c000c000,0x30f030f030f030f0,0xcc000000cc000000,0xc0ccccc0c0ccccc,0xcc00cccccc00cccc,0xf000f0f0f000f0f0,0x4ccccc004ccccc,0xffaa0000ffaa,0xcc80cc80cc80cc80,0x4c004c004c004c,0xffa00000ffa00000,0xffffffa0ffffffa0,0xffa00000ffa0,0x5f0000005f0000,0x5a5a5a5a5a5a5a5a,0xececa0a0ececa0a0,0xa0a0ececa0a0ecec,0xfa00f000fa00f0,0xf0ff0f00f0ff0f0,0xfafa0000fafa,0x5050f0f05050f0f0,0xf0f0a0a0f0f0a0a0,0xf0f05050f0f05050,0xa0a0f0f0a0a0f0f0,0xf0f03030f0f03030,0xa0aaaaa0a0aaaaa,0xaaaa0a0aaaaa0a0a,0xc0c0ccccc0c0cccc,0xeac8eac8eac8,0xfafa323a323a323a,0x3232faf2faf2faf2,0xeecc040c040c040c,0xf3c0f3c0ff00ff00,0xc8d50000c8d50000,0x372a372affaaffaa,0xffccffcc37003700,0xffff373fc8c00000,0xfbf33333c8c00000,0xcdcf050fc8c00000,0x373f373fc8c0c8c0,0xaaaaeaeaeaeaeaea,0xaaaa222a222a222a,0xff00ffc0ffc0ffc0,0xff00370037003700,0x3200fa00ff00ff00,0x88888aaaaaaaa,0x50fcdcfcccccccc,0xaa88228822882288,0x5544114411441144,0xfff8fff8fff8,0xff88ff8805000500,0x77007777007700,0xffff000e000e000e,0xfef0fef0fef0,0xeeee000e000e000e,0xffff0000000d0000,0xfdf0fdf0fdf0,0x2222ffffff00ff00,0x2222fff2fff2fff2,0xfff4fff4fff4,0xfbf0fbf0fbf0,0xeac80000eac80000,0xeac8eac8aa00aa00,0xffffaaaaaaaa,0xfa00fa00faaafaaa,0xc800c8aaeaaaea,0xc8ffc8ffc8ccc8cc,0xfbc83300fbc83300,0xfbfb3333c8c80000,0xccffccffc8c8c8c8,0xffff3737cccc0000,0x5c805c805c805c8,0x37373737fafafafa,0x3700370037323732,0xffff370037003700,0xffc80000c8c80000,0x2222222200220022,0xeaffeaffeaeaeaea,0xc8ff0000c8c80000,0xfa32fa32fa32,0xc8fac8fac8fa,0xccccc8c8cccc,0xfac80000fa000000,0xc8c8fafafafa,0xfafa000a000a000a,0xff00ffc8ffc8ffc8,0xf0f0f2f2f2f2f2f2,0xff00ff32ff32ff32,0xffc4ffc4ffc4,0xccc4ccc4ccc4,0xeaeaeaeaaaaaaaaa,0xffc0ffc0ff00ff00,0xc8c0000000000000,0xc8c00000ffff0000,0xfefcfefcfefc,0xffff040c040c040c,0xc8c00000faf0faf0,0x3230faf000000000,0xfafafafaeaeaeaea,0xfaf00000c8c00000,0xc8c00000cccccccc,0xff0aff0affaaffaa,0x50f050ffaf0faf0,0xcccc0000c8c00000,0xc8c00000cccc0000,0xfaf0fefcfefcfefc,0x40c040c040c,0xff00fff0fff0fff0,0xf3f3f3f3aa00aa00,0xe2c0e2c0aa00aa00,0xc0c0c0c0c8c0c8c0,0xaa44ee44ee44ee,0xaa00ee44ee44ee44,0xffaa33aa33aa33aa,0xaaccaaccaaccaa,0xffcc3300bb883300,0xcccf000f888a000a,0xccc0ccc0faf0faf0,0xffccff88ff88,0xffffff33aa22aa22,0xffcc0000aaaaaaaa,0xfaf8faf8faf8,0xffff050405040504,0x33ffffff00ff00,0xffcc774477447744,0xffccbb88bb88bb88,0xc000c0faf2faf2,0xf8faf8faf8fa,0x3330fffcfff0fff0,0x1144114455005500,0xfff0ccc0ccc0,0xffff000f000c000c,0x3333fff3fff0fff0,0x3333777744444444,0x3333ff33cc00cc00,0x333333ff00cc00cc,0xffffffff0fff0,0xfff00000000f0000,0xfafaf0faf0faf0fa,0x8888ff88ff88,0xaaaa666666666666,0xff0033cc33cc33cc,0xf8f8f8f8f8f8,0xf8f00000f8f00000,0xff88ff88aa88aa88,0xaa88aa88ff88ff88,0x33003300ff88ff88,0x880088ff88ff88,0xffff000000770000,0x88888888ff00ff00,0xff33ff3388008800,0xfff0fff088808880,0x77ff77ff00cc00cc,0x88808880fff0fff0,0x6666666600000000,0xdddd000088880000,0x7777777700440044,0xbb88bb88ff88ff88,0xff88ff88bb88bb88,0xfff8fff888888888,0x88888888fff8fff8,0x8f888f8888888888,0x7777777707000700,0x888888888f888f88,0xf8fff8ff88888888,0x2222222277227722,0xee00ee00ee00,0xee00ee00ee,0xff22ff22aa22aa22,0xaa22aa22ff22ff22,0x22222222ffaaffaa,0x22202220fff0fff0,0x22222222fff2fff2,0x222222222f222f22,0xf222f222ff22ff22,0xdddd000000dd0000,0xffffff22ff22ff22,0xdd00dd00dd00,0x4ff04ff04040404,0xffff040404040404,0xffccffccbb00bb00,0x5050505aaaaaaaa,0xfbc8fbc8fbc8fbc8,0x3737373704040404,0x37ff37ff00000000,0xffc8ffc8,0xff00ff00ffc8ffc8,0xc800c800fafafafa,0xfac8fac8,0xffccffccfac8fac8,0xfafafafa00c800c8,0xff33ff33fa32fa32,0x5cd05cd00cc00cc,0x32003200fafafafa,0x33003300fbfafbfa,0xcdcd050500000000,0xcdcd000005050000,0x33323332fffafffa,0xcdcccdcc05000500,0x5ff05ff04cc04cc,0xfa00fa00fa32fa32,0xfa00fa00fac8fac8,0xc800c800fa00fa00,0x3700370005000500,0xc8c80000fafa0000,0x3733373305000500,0xccc80000ccc80000,0xc8cc0000c8cc0000,0x3733373300000000,0xffff050005000500,0xffccffccffc8ffc8,0xc8c80000cccc0000,0x32323232fa32fa32,0xc8ccc8ccc8c8c8c8,0xcccc040404040404,0xcecccecc0a000a00,0xccceccce000a000a,0xf5f5f5f5aaaaaaaa,0xffccffcc0a080a08,0xff33ff330a020a02,0xccffccff080a080a,0xf5fdf5fd00cc00cc,0xeac0eac0eac0eac0,0xfefcfefc00000000,0xfefcfefc,0xffffffff040c040c,0xffffffff32303230,0xffff0000050f0000,0xfaf00000f0f00000,0xffccffccaa00aa00,0xfefcfefcaa00aa00,0x55ff55ff040c040c,0xfbf3fbf3aa00aa00,0xee44ee44aa00aa00,0xeecceecceac0eac0,0x3020302ffaaffaa,0xffccffcc00440044,0x220022ffaaffaa,0x33003300ffaaffaa,0xf3a2f3a2ffaaffaa,0xccaaccaa00aa00aa,0xf0e0f0e0f0a0f0a,0xccdd000000550000,0xa000affaaffaa,0x332233223f2a3f2a,0xccee000000000000,0xcceecceeccee,0xcccc000000880000,0xffccffcc00880088,0xcae0cae00aa00aa,0xaacceecceeccee,0xcc44cc44cc44,0xddccddccddcc,0xd0c0d0c05000500,0xccc8ccc8ccc0ccc0,0xff55ff55ffaaffaa,0xaa00aa0055005500,0xc0c0c0caaaaaaaa,0xcc00cc00aaaaaaaa,0xffcc0000aa880000,0xff33ff33aaaaaaaa,0xffccffccbb88bb88,0x3330333077707770,0x3f333f332a222a22,0xf300f300fbaafbaa,0xc0ccc0cceaeeeaee,0xbb33bb33ff00ff00,0xaa88aa88ff00ff00,0xd5ddd5ddc0ccc0cc,0xf3f3f3f3ff00ff00,0x22222222eeaaeeaa,0xffffffff33cc33cc,0xcc33cc3300000000,0xffccffcc000c000c,0xffffffff05040504,0xaf8caf8caa88aa88,0xffcc000000cc0000,0xaa88aa88aa88,0x554455445544,0xaa66aa66aa66aa66,0xffbbffbb00880088,0xaf2faf2faa22aa22,0xfaf2faf2,0xcccccc00cccc,0xee22ee22aa22aa22,0xaa22aa22ee22ee22,0x55dd55dd50dc50dc,0xaf23af23aa22aa22,0xffffbbaabbaabbaa,0x88aa88aa88aa,0xee22ee22aaaaaaaa,0xeee0eee0aaa0aaa0,0xee00ee00aaaaaaaa,0xeeee2222aaaaaaaa,0xff22ff22aaaaaaaa,0xffccff00ff00,0xf8faf8faf0faf0fa,0xffcc3300ff00ff00,0x2222222288888888,0x33003300cc00cc00,0x33003300cc00cc,0xbbbabbbafffafffa,0x23222322afaaafaa,0xf3f3f3f3fff0fff0,0x8c8c8c8caaaaaaaa,0xf333f333ff00ff00,0xcc88cc88aaaaaaaa,0xa000afffafffa,0xffff000000050000,0xfffcfffc000c000c,0xfffcfffcfffc,0xffff333033303330,0xccccccc0cccc,0xaaaa000a000a000a,0xccccfffcfffcfffc,0x333033303330,0xcfcccfcccfcc,0xaa88aa88aa80aa80,0xa5a5a5a5aaaaaaaa,0xc3c3c3c3cccccccc,0xf00ff00fff00ff00,0xaa00aa0000aa00aa,0xf0fff0fffff0fff0,0xf000f0f000f00,0xc8c8c8c8c8c0c8c0,0xaa55aa55aaaaaaaa,0xcc33cc33cccccccc,0xff00ff88ff88ff88,0xff00770077007700,0xaa00ee00ee00ee00,0xaa00ee00ee00ee,0xff00ff44ff44ff44,0xff00bb00bb00bb00,0xffaaff22ff22ff22,0x5500dd00dd00dd00,0xaaaa22aa22aa22aa,0xaa00aa88aa88aa88,0x5500554455445544,0xaaaaaaeeaaeeaaee,0xaaaaaa22aa22aa22,0xaa88aa88aa88aa,0x700070007000700,0xfffffffff8f8f8f8,0xf800f800f800f8,0xf8f80000f8f80000,0xf8f8f8f800000000,0x77007700000000,0xf0f8f0f8f0f8f0f8,0x7700770000000000,0x77007700,0x88ff88ff00000000,0xf8f8f8f8f0f0f0f0,0xff00ff00880088,0xf0f0f0f0f8f8f8f8,0xff00ff00ff88ff88,0x7777777722222222,0x88008888888888,0x44444444eeeeeeee,0xeeeeeeee44444444,0xe0e0e0e00000000,0x11ff11ff00000000,0xee00ee00000000,0xff11ff1100000000,0xfefefefef0f0f0f0,0xffeeffeeff00ff00,0xeeee000000000000,0xf0f0f0f0fefefefe,0xff00ff00ffeeffee,0xeeeeeeeee0e0e0e0,0xe0e0e0e0eeeeeeee,0xee00eeeeeeeeee,0xeeeeeeeeee00ee00,0xeeeeeeee00ee00ee,0xee00ee00eeeeeeee,0xfffffffff2f2f2f2,0xdd00dd00000000,0x22ff22ff00000000,0xf0f0f0f02020202,0xff00ff00220022,0xfdfdfdfdf0f0f0f0,0xddddddddd0d0d0d0,0x2f2f2f2f22222222,0xff22ff2222222222,0x22ff22ff22222222,0xb0b0b0b00000000,0xfbfbfbfb00000000,0xbbffbbff00000000,0xff44ff4400000000,0xbb00bb00000000,0xf0f0f0f04040404,0xff00ff00440044,0xff00ff00ff44ff44,0xfbfbfbfbf0f0f0f0,0xffbbffbbff00ff00,0xbbbbbbbbb0b0b0b0,0x4f4f4f4f44444444,0xbbbbbbbbbb00bb00,0x44444444ff44ff44,0xfafafafa50505050,0xc800c800c800c800,0xc8c8c8c8,0xfafefafefafefafe,0xfefefefefafafafa,0xfafafafac8c8c8c8,0xfafafafa32323232,0xcc04cc04cc04cc04,0xff05ff0500000000,0xfafffaff00000000,0x4040404cccccccc,0xfffafffaff00ff00,0xfafa000000000000,0xff00ff00fa00fa,0xfafafafa00fa00fa,0xfafffafffafafafa,0x3b3b3b3b00000000,0xc4ccc4ccc4ccc4cc,0xcc08cc08cc08cc08,0xff0aff0a00000000,0xccc4ccc4ccc4ccc4,0x8cc08cc08cc08cc,0xaff0aff00000000,0xc4c4c4c4cccccccc,0xff0aff0aff00ff00,0xcccccccc08080808,0xff00ff000a000a,0xccccccccc4c4c4c4,0xff00ff00ff0aff0a,0x8080808cccccccc,0xcececece0a0a0a0a,0xf4fcf4fcf4fcf4fc,0xbb33bb3300000000,0x44cc44cccccccccc,0xf0f0f0f0a000a00,0xcccccccc44cc44cc,0xf5fff5fff0f0f0f0,0x54fc54fc54fc54fc,0x55ff55ff50f050f0,0xaf0faf0faa00aa00,0xaaffaaffaa00aa00,0x55005500ffaaffaa,0xffaaffaa55005500,0xc080c080c080c08,0xfcf8fcf8fcf8fcf8,0x3377337700000000,0xffeeffeeffaaffaa,0xffaaffaacc88cc88,0xffaaffaa33223322,0xf0a0f0a00000000,0xffaaffaaf0a0f0a0,0xf0a0f0a0ffaaffaa,0xffaaffaa00aa00aa,0x440044cccccccc,0xfffafffaf0f0f0f0,0xf0f0f0f0f0a0f0a,0xf0f0f0f0fffafffa,0xcceeccee,0xfcf4fcf4fcf4fcf4,0xc040c040c040c04,0x33bb33bb00000000,0xc0c8c0c8c0c8c0c8,0xf0faf0fa00000000,0xf050f0500000000,0xcc44cc44cccccccc,0xf0faf0faf0f0f0f0,0xf0f0f0f000a000a,0xcccccccccc44cc44,0xf0f0f0f0f0faf0fa,0xfff5fff5f0f0f0f0,0xaa00aacceeccee,0xff55ff55f050f050,0xfaf0faf00aa00aa,0xddccddcc00000000,0xf8fcf8fcf8fcf8fc,0x80c080c080c080c,0x88cc88cc00000000,0xffffffff88cc88cc,0xa0f0a0f00000000,0x88cc88cccccccccc,0xcccccccc44004400,0xf0f0f0f05000500,0xcccccccc88cc88cc,0x44004400cccccccc,0xfafffafff0f0f0f0,0xa8fca8fca8fca8fc,0x1100110055005500,0xaaffaaff88cc88cc,0x55005500ddccddcc,0xaaffaaffa0f0a0f0,0x5f0f5f0f55005500,0xf4f4f4f4fcfcfcfc,0x40404040c0c0c0c,0xff44ff44ffccffcc,0x44004400cc00cc,0xc8c8c8c8c0c0c0c0,0xfffafffafff0fff0,0xfa00fa00f000f0,0xfafa0000f0f00000,0xcc88cc88cc00cc00,0xf0a0f0a0f000f00,0x88cc88cc00cc00cc,0xf5f0f5f0fff0fff0,0x54545454fcfcfcfc,0xeeaaeeaacc00cc00,0x55445544ffccffcc,0xaaeeaaee00cc00cc,0xbbaabbaa33003300,0x55555555cccccccc,0xaaaaaaaacccccccc,0x55505550fff0fff0,0xafaaafaa0f000f00,0x55555555ff00ff00,0xfcfcfcfca8a8a8a8,0xc0c0c0c08080808,0xffffffffaaeeaaee,0xfcfcfcfcf8f8f8f8,0xff00ffaaaaaaaa,0xcc00cc00cc44cc44,0xfcfcfcfcf4f4f4f4,0xcc00cc00440044,0xcccc000044440000,0xc0c0c0c0c8c8c8c8,0xf000f000fa00fa,0xcc00cc00cc88cc88,0xcc00cc88cc88cc,0xfcfcfcfc54545454,0xc0c0c0caeaeaeae,0xd0d0d0d0c0c0c0c,0xf8f8f8f8fcfcfcfc,0x80808080c0c0c0c,0xff88ff88ffccffcc,0xcc44cc44cc00cc00,0xa8a8a8a8fcfcfcfc,0xaa88aa88ffccffcc,0x5511551100000000,0x7755775533003300,0x5757575700000000,0xabababab00000000,0x3ff03ff00000000,0xfc00fc00000000,0xff03ff0300000000,0xfefefefeaaaaaaaa,0xff00ff00fffcfffc,0xfc00fcfcfcfcfc,0xfcfcfcfcfc00fc00,0xfcfcfcfc00fc00fc,0xfc00fc00fcfcfcfc,0xffffffff08080808,0xaeaeaeae00000000,0xffffffff04040404,0x5d5d5d5d00000000,0xf3fff3ff00000000,0xff0cff0c00000000,0xc000c00000000,0xcff0cff00000000,0xff00ff000c000c,0xff00ff00ff0cff0c,0xc000c0c0c0c0c,0xc0c0c0c0c000c00,0xc0c0c0c000c000c,0xc000c000c0c0c0c,0xeeaaeeaa,0xdd55dd5500000000,0xfcf0fcf000000000,0x30f030f00000000,0xfcf0fcf0f0f0f0f0,0xf0f0f0f0c000c00,0xf0f0f0f0fcf0fcf0,0xf3fff3fff0f0f0f0,0x33ff33ff30f030f0,0xcf0fcf0fcc00cc00,0x33ff33ff33003300,0xaabbaabb00000000,0xf0c0f0c,0xffccffccf0c0f0c0,0xf0c0f0c0ffccffcc,0xffeeffeeaaaaaaaa,0xfffcfffcf0f0f0f0,0xf0f0f0f0fffcfffc,0xffffffff00880088,0xaaeeaaee00000000,0xffffffff00440044,0xfffffffff0fcf0fc,0xf0fcf0fc00000000,0xf0fcf0fcf0f0f0f0,0xf0f0f0f0f0fcf0fc,0xcc00cc00c000c0,0xc000c000cc00cc,0xbbaabbaa00000000,0x7755775500000000,0xc0f0c0f00000000,0xf0f0f0f03000300,0xeeffeeffaaaaaaaa,0xfcfffcfff0f0f0f0,0xccffccffc0f0c0f0,0x3f0f3f0f33003300,0x3333ffff3030f0f0,0x3333ffff3300ff00,0xcccc0000ffccff00,0xeeee0000aaaa0000,0xdddd000055550000,0xfc00fc00f000f0,0xfcfc0000f0f00000,0xeeaaeeaaaaaaaaaa,0x5544554455005500,0xaaeeaaeeaaaaaaaa,0xc0ccc0cc00000000,0xfafafafaf8f8f8f8,0xffaaffaaff88ff88,0xa0a0a0a08080808,0x505050504040404,0xff00ffcccccccc,0xff00ff00cccccccc,0xfafafafaf2f2f2f2,0xffaaffaaff22ff22,0xfff0fff0fffcfffc,0xf000f000fc00fc,0xf000f000f0c0f0c,0xfff0fff0f3f0f3f0,0xccc0ccc0,0xf000f00cfcccfcc,0x444c444c444c444c,0x555f555f00000000,0xffffffff000a000a,0x888c888c888c888c,0xaaafaaaf00000000,0xccc00000ccc00000,0x333f333f00000000,0xfffcfffc,0xffffffff33303330,0xfffafffaaaaaaaaa,0xccc0ccc0cccccccc,0xfff00000ffff0000,0x8c888c888c888c88,0x4c444c444c444c44,0x5f555f5500000000,0x8a888a888a888a88,0xcfcccfcc00000000,0xcfcccfcc,0xeaeeeaeeeaeeeaee,0xc0ccc0cccccccccc,0xaaaaaaaa0a000a00,0xcccccccc0c000c00,0xfafffaffaaaaaaaa,0xc000c00cccccccc,0x444444444c4c4c4c,0xffaaffaaffa0ffa0,0x888888888c8c8c8c,0xeeeeeeeeeaeaeaea,0xcc00cc0ccc0ccc,0xcc00cc00cc0ccc0c,0xcdcdcdcdcccccccc,0x4c4c4c4c44444444,0xcf00cf00cc00cc,0xffc0ffc0ffccffcc,0xcc0ccc0ccc00cc00,0xcc44cc4444444444,0xf0c0f0c0c0c0c0c,0xf0fcf0fcfcfcfcfc,0xfff00000f0f00000,0x4444444444cc44cc,0xfafafafafaf0faf0,0x8888888888cc88cc,0xfcfcfcfcfcf0fcf0,0xcccc0000cc000000,0xc0c0c0c0c0ccc0cc,0x44444444cc44cc44,0xfafafafaf0faf0fa,0xeeeeeeeeaaeeaaee,0xfcfcfcfcf0fcf0fc,0xc0c0c0c0ccc0ccc0,0x88cc88cc88888888,0x44cc44cc44444444,0xaabbaabbaaaaaaaa,0xaa88aa88aaaaaaaa,0xf0f3f0f3f0f0f0f0,0xfcf0fcf0fcfcfcfc,0xc0ccc0ccc0c0c0c0,0x44444444,0xa0a0a0a,0xaa00aa00,0xffffffffffaaffaa,0x55005500,0xeeeeeeeecccccccc,0xcc00cc00]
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
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[],[[]],[3,4],[0,1,2,5,6,7])
theorem s0_tp:TabsP true s0_R s0_T s0_t:=mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide+kernel)
def s0_PM:List Nat:=[8,16]
def s0_QM:List Nat:=[1,2,4,32,64,0x80]
def s0_C16:=toC16 s0_t.cuts
def s0_K16:=toC16 (s0_t.kws.map mkKwM)
theorem s0_cfg:DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 0xfff s0_PM s0_QM s0_C16 s0_K16:=mkDagCfg s0_B s0_tp (by decide+kernel)
def s0_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s0s:=Packed.states g_in3 g_bank 11
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 15 [0xdc5b558be02c23d214,0x868fc8d2b11a9022c8,0x8e1671c61ac09561a1,0xda9e2234e38c3c7241,1]
set_option maxHeartbeats 0 in
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s0h 0 0 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide+kernel)
def s0_x_2:=toC16 s0_d_2
set_option maxHeartbeats 0 in
theorem s0_n_2:15=s0_d_2.length:=rfl
def s0_d_3:=s0s 12 [0xf1f707c81e11e3d20f,0xedc79868f603c10f14,0xed479e1e1063c]
set_option maxHeartbeats 0 in
theorem s0_l_3:LevelN true s0_T 3 s0_d_3:=levelStep_fast (nl:=15) (nx:=s0_x_2) (s0h 12 0 [0x340d00d]) s0_cfg s0_l_2 s0_n_2 rfl (by decide+kernel)
def s0_x_3:=toC16 s0_d_3
set_option maxHeartbeats 0 in
theorem s0_n_3:12=s0_d_3.length:=rfl
def s0_d_4:=s0s 1 [7]
set_option maxHeartbeats 0 in
theorem s0_l_4:LevelN true s0_T 4 s0_d_4:=levelStep_fast (nl:=12) (nx:=s0_x_3) (s0h 6 0 [0]) s0_cfg s0_l_3 s0_n_3 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T:Nat:=0x6666666666666666
def s1_R:List Nat:=[0,1]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
def s1_Z:List SliceD:=[]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=fun _ h=>by cases h
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[],[[]],[1,2],[0,3])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide+kernel)
def s1_PM:List Nat:=[2,4]
def s1_QM:List Nat:=[1,8]
def s1_C16:=toC16 s1_t.cuts
def s1_K16:=toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 0 0 3 2 2 4 5 15 s1_PM s1_QM s1_C16 s1_K16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (_:Nat):Nat×Nat:=(65536,65536)
def s1s:=Packed.states g_in2 g_bank 11
def s1h:=Packed.hints s1_code
def s1_d_2:=s1s 1 [3]
set_option maxHeartbeats 0 in
theorem s1_l_2:LevelN true s1_T 2 s1_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s1h 0 0 [0]) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T:Nat:=0x9a9a9a9a9a9a9a9a
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
theorem s2_s_0:SliceProp true s2_R s2_T (0x3333333333333333,3,[0,2],false):=mkSlice (w:=0) s2_B s1_B s1_L (by decide+kernel)
def s2_Z:List SliceD:=[(0x3333333333333333,3,[0,2],false)]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=by
 intro s hs;simp only [s2_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s2_s_0
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[],[[]],[1,3,4,7],[0,2,5,6])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide+kernel)) (by decide+kernel)
def s2_PM:List Nat:=[2,8,16,0x80]
def s2_QM:List Nat:=[1,4,32,64]
def s2_C16:=toC16 s2_t.cuts
def s2_K16:=toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 1 1 15 4 4 16 0x1111 0xffff s2_PM s2_QM s2_C16 s2_K16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (_:Nat):Nat×Nat:=(65536,65536)
def s2s:=Packed.states g_in3 g_bank 11
def s2h:=Packed.hints s2_code
def s2_d_3:=s2s 1 [7]
set_option maxHeartbeats 0 in
theorem s2_l_3:LevelN true s2_T 3 s2_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s2h 0 1 [0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T:Nat:=0x8e8e8e8e8e8e8e8e
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
def s3_Z:List SliceD:=[]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=fun _ h=>by cases h
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,7],[0,4,5,6])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide+kernel)
def s3_PM:List Nat:=[2,4,8,0x80]
def s3_QM:List Nat:=[1,16,32,64]
def s3_C16:=toC16 s3_t.cuts
def s3_K16:=toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 0x1111 0xffff s3_PM s3_QM s3_C16 s3_K16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (_:Nat):Nat×Nat:=(65536,65536)
def s3s:=Packed.states g_in3 g_bank 11
def s3h:=Packed.hints s3_code
def s3_d_3:=s3s 1 [7]
set_option maxHeartbeats 0 in
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s3h 0 0 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T:Nat:=0x6e6e6e6e6e6e6e6e
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
theorem s4_s_0:SliceProp true s4_R s4_T (0xf0f0f0f0f0f0f0f0,3,[0,1],false):=mkSlice (w:=4) s4_B s1_B s1_L (by decide+kernel)
def s4_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=by
 intro s hs;simp only [s4_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s4_s_0
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5,6],[0,4,7])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide+kernel)) (by decide+kernel)
def s4_PM:List Nat:=[2,4,8,32,64]
def s4_QM:List Nat:=[1,16,0x80]
def s4_C16:=toC16 s4_t.cuts
def s4_K16:=toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 1 1 7 5 3 8 0x1249 0x7fff s4_PM s4_QM s4_C16 s4_K16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (_:Nat):Nat×Nat:=(65536,65536)
def s4s:=Packed.states g_in3 g_bank 11
def s4h:=Packed.hints s4_code
def s4_d_3:=s4s 1 [7]
set_option maxHeartbeats 0 in
theorem s4_l_3:LevelN true s4_T 3 s4_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s4h 0 1 [0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T:Nat:=0x2c2c2c2c2c2c2c2c
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
theorem s5_s_0:SliceProp true s5_R s5_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s5_B s1_B s1_L (by decide+kernel)
def s5_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=by
 intro s hs;simp only [s5_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s5_s_0
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5],[0,1,4,6,7])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide+kernel)) (by decide+kernel)
def s5_PM:List Nat:=[4,8,32]
def s5_QM:List Nat:=[1,2,16,64,0x80]
def s5_C16:=toC16 s5_t.cuts
def s5_K16:=toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 1 1 31 3 5 32 0x421 0x7fff s5_PM s5_QM s5_C16 s5_K16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (_:Nat):Nat×Nat:=(65536,65536)
def s5s:=Packed.states g_in3 g_bank 11
def s5h:=Packed.hints s5_code
def s5_d_3:=s5s 1 [7]
set_option maxHeartbeats 0 in
theorem s5_l_3:LevelN true s5_T 3 s5_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s5h 0 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T:Nat:=0x9ab29ab29ab29ab2
def s6_R:List Nat:=[0,1,2,3]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,3,11)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0x3300330033003300,3,[0,2],false):=mkSlice (w:=8) s6_B s1_B s1_L (by decide+kernel)
theorem s6_s_1:SliceProp true s6_R s6_T (0xaaaaaaaaaaaaaaaa,5,[2,3,1],true):=mkSlice (w:=1) s6_B s0_B s0_L (by decide+kernel)
theorem s6_s_2:SliceProp true s6_R s6_T (0xf0f0f0f0f0f0f0f0,4,[3,1,0],true):=mkSlice (w:=4) s6_B s5_B s5_L (by decide+kernel)
theorem s6_s_3:SliceProp true s6_R s6_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s6_B s4_B s4_L (by decide+kernel)
theorem s6_s_4:SliceProp true s6_R s6_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s6_B s2_B s2_L (by decide+kernel)
theorem s6_s_5:SliceProp true s6_R s6_T (0xff00ff00ff00ff,4,[0,2,1],false):=mkSlice (w:=0) s6_B s3_B s3_L (by decide+kernel)
def s6_Z:List SliceD:=[(0x3300330033003300,3,[0,2],false),(0xaaaaaaaaaaaaaaaa,5,[2,3,1],true),(0xf0f0f0f0f0f0f0f0,4,[3,1,0],true),(0x3333333333333333,4,[0,2,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xff00ff00ff00ff,4,[0,2,1],false)]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=by
 intro s hs;simp only [s6_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
 · exact s6_s_0
 · exact s6_s_1
 · exact s6_s_2
 · exact s6_s_3
 · exact s6_s_4
 · exact s6_s_5
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(1,[(2,0,2)]),(3,[]),(4,[]),(5,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[],[[]],[1,4,5,7,9,11,12,15],[0,2,3,6,8,10,13,14])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide+kernel)) (by decide+kernel)
def s6_PM:List Nat:=[2,16,32,0x80,0x200,0x800,0x1000,0x8000]
def s6_QM:List Nat:=[1,4,8,64,0x100,0x400,0x2000,0x4000]
def s6_C16:=toC16 s6_t.cuts
def s6_K16:=toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 7 7 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s6_PM s6_QM s6_C16 s6_K16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65537,1))
def s6s:=Packed.states g_in4 g_bank 11
def s6h:=Packed.hints s6_code
def s6_d_5:=s6s 1 [0x3b51f]
set_option maxHeartbeats 0 in
theorem s6_l_5:LevelN true s6_T 5 s6_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s6h 0 7 [0]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide+kernel)
def s6_x_5:=toC16 s6_d_5
set_option maxHeartbeats 0 in
theorem s6_n_5:1=s6_d_5.length:=rfl
def s6_d_6:=s6s 1 [15]
set_option maxHeartbeats 0 in
theorem s6_l_6:LevelN true s6_T 6 s6_d_6:=levelStep_fast (nl:=1) (nx:=s6_x_5) (s6h 2 7 [6]) s6_cfg s6_l_5 s6_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

def s7_T:Nat:=0xacacacacacacacac
def s7_R:List Nat:=[0,1,2]
def s7_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
def s7_Z:List SliceD:=[]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=fun _ h=>by cases h
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide+kernel)
def s7_PM:List Nat:=[4,8,32,0x80]
def s7_QM:List Nat:=[1,2,16,64]
def s7_C16:=toC16 s7_t.cuts
def s7_K16:=toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 0x1111 0xffff s7_PM s7_QM s7_C16 s7_K16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (_:Nat):Nat×Nat:=(65536,65536)
def s7s:=Packed.states g_in3 g_bank 11
def s7h:=Packed.hints s7_code
def s7_d_2:=s7s 1 [7]
set_option maxHeartbeats 0 in
theorem s7_l_2:LevelN true s7_T 2 s7_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s7h 0 0 [0]) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T:Nat:=0x98b098b098b098b0
def s8_R:List Nat:=[0,1,2,3]
def s8_E:List (Nat×Nat×Nat):=[(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
theorem s8_s_0:SliceProp true s8_R s8_T (0xf000f000f000f000,3,[0,1],true):=mkSlice (w:=12) s8_B s1_B s1_L (by decide+kernel)
theorem s8_s_1:SliceProp true s8_R s8_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s8_B s7_B s7_L (by decide+kernel)
def s8_Z:List SliceD:=[(0xf000f000f000f000,3,[0,1],true),(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=by
 intro s hs;simp only [s8_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s8_s_0
 · exact s8_s_1
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[],[[]],[4,5,7,11,12,15],[0,1,2,3,6,8,9,10,13,14])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide+kernel)) (by decide+kernel)
def s8_PM:List Nat:=[16,32,0x80,0x800,0x1000,0x8000]
def s8_QM:List Nat:=[1,2,4,8,64,0x100,0x200,0x400,0x2000,0x4000]
def s8_C16:=toC16 s8_t.cuts
def s8_K16:=toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 2 2 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s8_PM s8_QM s8_C16 s8_K16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s8s:=Packed.states g_in4 g_bank 11
def s8h:=Packed.hints s8_code
def s8_d_3:=s8s 2 [0x5050c8ca2426]
set_option maxHeartbeats 0 in
theorem s8_l_3:LevelN true s8_T 3 s8_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s8h 0 2 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide+kernel)
def s8_x_3:=toC16 s8_d_3
set_option maxHeartbeats 0 in
theorem s8_n_3:2=s8_d_3.length:=rfl
def s8_d_4:=s8s 3 [0x505e40fa41f]
set_option maxHeartbeats 0 in
theorem s8_l_4:LevelN true s8_T 4 s8_d_4:=levelStep_fast (nl:=2) (nx:=s8_x_3) (s8h 2 2 [14]) s8_cfg s8_l_3 s8_n_3 rfl (by decide+kernel)
def s8_x_4:=toC16 s8_d_4
set_option maxHeartbeats 0 in
theorem s8_n_4:3=s8_d_4.length:=rfl
def s8_d_5:=s8s 1 [15]
set_option maxHeartbeats 0 in
theorem s8_l_5:LevelN true s8_T 5 s8_d_5:=levelStep_fast (nl:=3) (nx:=s8_x_4) (s8h 2 2 [2]) s8_cfg s8_l_4 s8_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T:Nat:=0x3c803c803c803c8
def s9_R:List Nat:=[0,1,2,3]
def s9_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
theorem s9_s_0:SliceProp true s9_R s9_T (0x5555555555555555,5,[1,2,3],false):=mkSlice (w:=0) s9_B s0_B s0_L (by decide+kernel)
def s9_Z:List SliceD:=[(0x5555555555555555,5,[1,2,3],false)]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=by
 intro s hs;simp only [s9_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s9_s_0
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[],[[]],[3,6,7,8,9],[0,1,2,4,5,10,11,12,13,14,15])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide+kernel)) (by decide+kernel)
def s9_PM:List Nat:=[8,64,0x80,0x100,0x200]
def s9_QM:List Nat:=[1,2,4,16,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s9_C16:=toC16 s9_t.cuts
def s9_K16:=toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 1 1 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s9_PM s9_QM s9_C16 s9_K16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (_:Nat):Nat×Nat:=(65536,65536)
def s9s:=Packed.states g_in4 g_bank 11
def s9h:=Packed.hints s9_code
def s9_d_5:=s9s 1 [15]
set_option maxHeartbeats 0 in
theorem s9_l_5:LevelN true s9_T 5 s9_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s9h 0 1 [0]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T:Nat:=0x606060606060606
def s10_R:List Nat:=[0,1,2]
def s10_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0xf0f0f0f0f0f0f0f,3,[0,1],false):=mkSlice (w:=0) s10_B s1_B s1_L (by decide+kernel)
def s10_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[0,1],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s10_s_0
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[],[[]],[1,2],[0,3,4,5,6,7])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[2,4]
def s10_QM:List Nat:=[1,8,16,32,64,0x80]
def s10_C16:=toC16 s10_t.cuts
def s10_K16:=toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 1 1 63 2 6 64 65 0xfff s10_PM s10_QM s10_C16 s10_K16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (_:Nat):Nat×Nat:=(65536,65536)
def s10s:=Packed.states g_in3 g_bank 11
def s10h:=Packed.hints s10_code
def s10_d_3:=s10s 1 [7]
set_option maxHeartbeats 0 in
theorem s10_l_3:LevelN true s10_T 3 s10_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s10h 0 1 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T:Nat:=0x1e1e1e1e1e1e1e1e
def s11_R:List Nat:=[0,1,2]
def s11_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s11_B s1_B s1_L (by decide+kernel)
def s11_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s11_s_0
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,4],[0,5,6,7])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[2,4,8,16]
def s11_QM:List Nat:=[1,32,64,0x80]
def s11_C16:=toC16 s11_t.cuts
def s11_K16:=toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 1 1 15 4 4 16 0x1111 0xffff s11_PM s11_QM s11_C16 s11_K16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (_:Nat):Nat×Nat:=(65536,65536)
def s11s:=Packed.states g_in3 g_bank 11
def s11h:=Packed.hints s11_code
def s11_d_3:=s11s 1 [7]
set_option maxHeartbeats 0 in
theorem s11_l_3:LevelN true s11_T 3 s11_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s11h 0 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T:Nat:=0xa9aca9aca9aca9ac
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
theorem s12_s_0:SliceProp true s12_R s12_T (0x5555555555555555,4,[1,3,2],false):=mkSlice (w:=0) s12_B s10_B s10_L (by decide+kernel)
theorem s12_s_1:SliceProp true s12_R s12_T (0xff00ff00ff00ff00,4,[1,2,0],true):=mkSlice (w:=8) s12_B s11_B s11_L (by decide+kernel)
theorem s12_s_2:SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f,4,[1,0,3],false):=mkSlice (w:=0) s12_B s2_B s2_L (by decide+kernel)
def s12_Z:List SliceD:=[(0x5555555555555555,4,[1,3,2],false),(0xff00ff00ff00ff00,4,[1,2,0],true),(0xf0f0f0f0f0f0f0f,4,[1,0,3],false)]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=by
 intro s hs;simp only [s12_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s12_s_0
 · exact s12_s_1
 · exact s12_s_2
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[],[[]],[2,3,5,7,8,11,13,15],[0,1,4,6,9,10,12,14])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide+kernel)) (by decide+kernel)
def s12_PM:List Nat:=[4,8,32,0x80,0x100,0x800,0x2000,0x8000]
def s12_QM:List Nat:=[1,2,16,64,0x200,0x400,0x1000,0x4000]
def s12_C16:=toC16 s12_t.cuts
def s12_K16:=toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 3 3 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s12_PM s12_QM s12_C16 s12_K16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (_:Nat):Nat×Nat:=(65536,65536)
def s12s:=Packed.states g_in4 g_bank 11
def s12h:=Packed.hints s12_code
def s12_d_5:=s12s 1 [15]
set_option maxHeartbeats 0 in
theorem s12_l_5:LevelN true s12_T 5 s12_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s12h 0 3 [0]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T:Nat:=0x3a803a803a803a8
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s13_B s11_B s11_L (by decide+kernel)
def s13_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s13_s_0
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[],[[]],[3,5,7,8,9],[0,1,2,4,6,10,11,12,13,14,15])
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[8,32,0x80,0x100,0x200]
def s13_QM:List Nat:=[1,2,4,16,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s13_C16:=toC16 s13_t.cuts
def s13_K16:=toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 1 1 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s13_PM s13_QM s13_C16 s13_K16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (_:Nat):Nat×Nat:=(65536,65536)
def s13s:=Packed.states g_in4 g_bank 11
def s13h:=Packed.hints s13_code
def s13_d_4:=s13s 1 [15]
set_option maxHeartbeats 0 in
theorem s13_l_4:LevelN true s13_T 4 s13_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s13h 0 1 [0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T:Nat:=0x1a1a1a1a1a1a1a1a
def s14_R:List Nat:=[0,1,2]
def s14_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0x3333333333333333,3,[0,2],false):=mkSlice (w:=0) s14_B s1_B s1_L (by decide+kernel)
def s14_Z:List SliceD:=[(0x3333333333333333,3,[0,2],false)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s14_s_0
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[],[[]],[1,3,4],[0,2,5,6,7])
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[2,8,16]
def s14_QM:List Nat:=[1,4,32,64,0x80]
def s14_C16:=toC16 s14_t.cuts
def s14_K16:=toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 1 1 31 3 5 32 0x421 0x7fff s14_PM s14_QM s14_C16 s14_K16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (_:Nat):Nat×Nat:=(65536,65536)
def s14s:=Packed.states g_in3 g_bank 11
def s14h:=Packed.hints s14_code
def s14_d_3:=s14s 1 [7]
set_option maxHeartbeats 0 in
theorem s14_l_3:LevelN true s14_T 3 s14_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s14h 0 1 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T:Nat:=0xaadcaadcaadcaadc
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0xf0f0f0f0f0f0f0f0,4,[3,1,0],true):=mkSlice (w:=4) s15_B s14_B s14_L (by decide+kernel)
def s15_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,4,[3,1,0],true)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s15_s_0
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[],[[]],[2,3,4,6,7,9,11,13,15],[0,1,5,8,10,12,14])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[4,8,16,64,0x80,0x200,0x800,0x2000,0x8000]
def s15_QM:List Nat:=[1,2,32,0x100,0x400,0x1000,0x4000]
def s15_C16:=toC16 s15_t.cuts
def s15_K16:=toC16 (s15_t.kws.map mkKwM)
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 1 1 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s15_PM s15_QM s15_C16 s15_K16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (_:Nat):Nat×Nat:=(65536,65536)
def s15s:=Packed.states g_in4 g_bank 11
def s15h:=Packed.hints s15_code
def s15_d_4:=s15s 1 [15]
set_option maxHeartbeats 0 in
theorem s15_l_4:LevelN true s15_T 4 s15_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s15h 0 1 [0]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T:Nat:=0x6ee06ee06ee06ee
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,3,11)]
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s16_B s10_B s10_L (by decide+kernel)
def s16_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s16_s_0
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,5,6,7,9,10],[0,4,8,11,12,13,14,15])
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[2,4,8,32,64,0x80,0x200,0x400]
def s16_QM:List Nat:=[1,16,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def s16_C16:=toC16 s16_t.cuts
def s16_K16:=toC16 (s16_t.kws.map mkKwM)
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s16_PM s16_QM s16_C16 s16_K16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (_:Nat):Nat×Nat:=(65536,65536)
def s16s:=Packed.states g_in4 g_bank 11
def s16h:=Packed.hints s16_code
def s16_d_4:=s16s 1 [15]
set_option maxHeartbeats 0 in
theorem s16_l_4:LevelN true s16_T 4 s16_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s16h 0 1 [0]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T:Nat:=0xa8eea8eea8eea8ee
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,1,9)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s17_B s3_B s3_L (by decide+kernel)
def s17_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s17_s_0
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,5,6,7,11,13,15],[0,4,8,9,10,12,14])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[2,4,8,32,64,0x80,0x800,0x2000,0x8000]
def s17_QM:List Nat:=[1,16,0x100,0x200,0x400,0x1000,0x4000]
def s17_C16:=toC16 s17_t.cuts
def s17_K16:=toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 1 1 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s17_PM s17_QM s17_C16 s17_K16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (_:Nat):Nat×Nat:=(65536,65536)
def s17s:=Packed.states g_in4 g_bank 11
def s17h:=Packed.hints s17_code
def s17_d_4:=s17s 1 [15]
set_option maxHeartbeats 0 in
theorem s17_l_4:LevelN true s17_T 4 s17_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s17h 0 1 [0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T:Nat:=0x9898989898989898
def s18_R:List Nat:=[0,1,2]
def s18_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
theorem s18_s_0:SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f0,3,[0,1],true):=mkSlice (w:=4) s18_B s1_B s1_L (by decide+kernel)
def s18_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],true)]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=by
 intro s hs;simp only [s18_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s18_s_0
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[],[[]],[3,4,7],[0,1,2,5,6])
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide+kernel)) (by decide+kernel)
def s18_PM:List Nat:=[8,16,0x80]
def s18_QM:List Nat:=[1,2,4,32,64]
def s18_C16:=toC16 s18_t.cuts
def s18_K16:=toC16 (s18_t.kws.map mkKwM)
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 1 1 31 3 5 32 0x421 0x7fff s18_PM s18_QM s18_C16 s18_K16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (_:Nat):Nat×Nat:=(65536,65536)
def s18s:=Packed.states g_in3 g_bank 11
def s18h:=Packed.hints s18_code
def s18_d_3:=s18s 1 [7]
set_option maxHeartbeats 0 in
theorem s18_l_3:LevelN true s18_T 3 s18_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s18h 0 1 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T:Nat:=0xa9acfd44a9acfd44
def s19_R:List Nat:=[0,1,2,3,4]
def s19_E:List (Nat×Nat×Nat):=[(0,2,3),(1,0,2),(2,9,13),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0x3300000033000000,3,[0,2],true):=mkSlice (w:=24) s19_B s1_B s1_L (by decide+kernel)
theorem s19_s_1:SliceProp true s19_R s19_T (0x505000005050000,3,[1,3],false):=mkSlice (w:=16) s19_B s1_B s1_L (by decide+kernel)
theorem s19_s_2:SliceProp true s19_R s19_T (0xf0000000f000000,3,[0,1],true):=mkSlice (w:=24) s19_B s1_B s1_L (by decide+kernel)
theorem s19_s_3:SliceProp true s19_R s19_T (0xc000c000c000c0,3,[0,4],true):=mkSlice (w:=6) s19_B s1_B s1_L (by decide+kernel)
theorem s19_s_4:SliceProp true s19_R s19_T (0xc0c0c0c0c0c0c0c,5,[3,4,0],true):=mkSlice (w:=2) s19_B s0_B s0_L (by decide+kernel)
theorem s19_s_5:SliceProp true s19_R s19_T (0x505050505050505,4,[1,3,4],false):=mkSlice (w:=0) s19_B s4_B s4_L (by decide+kernel)
theorem s19_s_6:SliceProp true s19_R s19_T (0x5555000055550000,4,[1,3,2],false):=mkSlice (w:=16) s19_B s10_B s10_L (by decide+kernel)
theorem s19_s_7:SliceProp true s19_R s19_T (0x3300330033003300,4,[4,0,2],true):=mkSlice (w:=8) s19_B s5_B s5_L (by decide+kernel)
theorem s19_s_8:SliceProp true s19_R s19_T (0x3333333333333333,6,[2,0,3,4],false):=mkSlice (w:=0) s19_B s8_B s8_L (by decide+kernel)
theorem s19_s_9:SliceProp true s19_R s19_T (0xff00ff00ff00ff,6,[4,0,1,2],false):=mkSlice (w:=0) s19_B s8_B s8_L (by decide+kernel)
theorem s19_s_10:SliceProp true s19_R s19_T (0x5555555555555555,5,[1,3,2,4],false):=mkSlice (w:=0) s19_B s16_B s16_L (by decide+kernel)
theorem s19_s_11:SliceProp true s19_R s19_T (0xf0f00000f0f,4,[1,3,0],false):=mkSlice (w:=0) s19_B s3_B s3_L (by decide+kernel)
theorem s19_s_12:SliceProp true s19_R s19_T (0xcc00cc00cc00cc,4,[2,0,4],true):=mkSlice (w:=2) s19_B s5_B s5_L (by decide+kernel)
theorem s19_s_13:SliceProp true s19_R s19_T (0xf000f000f000f0,4,[0,4,1],false):=mkSlice (w:=4) s19_B s18_B s18_L (by decide+kernel)
theorem s19_s_14:SliceProp true s19_R s19_T (0xffff0000ffff0000,6,[0,1,2,3],false):=mkSlice (w:=16) s19_B s12_B s12_L (by decide+kernel)
theorem s19_s_15:SliceProp true s19_R s19_T (0xffff0000ffff,5,[3,1,2,0],false):=mkSlice (w:=0) s19_B s17_B s17_L (by decide+kernel)
theorem s19_s_16:SliceProp true s19_R s19_T (0xc0c0c0c0c0c0c0c0,4,[4,3,0],true):=mkSlice (w:=6) s19_B s14_B s14_L (by decide+kernel)
theorem s19_s_17:SliceProp true s19_R s19_T (0xff00ff00ff00ff00,5,[4,1,2,0],true):=mkSlice (w:=8) s19_B s13_B s13_L (by decide+kernel)
theorem s19_s_18:SliceProp true s19_R s19_T (0xf000f000f000f00,4,[4,0,1],true):=mkSlice (w:=8) s19_B s5_B s5_L (by decide+kernel)
theorem s19_s_19:SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f0,5,[0,3,1,4],false):=mkSlice (w:=4) s19_B s15_B s15_L (by decide+kernel)
theorem s19_s_20:SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f,7,[1,0,3,4],false):=mkSlice (w:=0) s19_B s6_B s6_L (by decide+kernel)
theorem s19_s_21:SliceProp true s19_R s19_T (0x3030303030303030,3,[0,3,4],false):=mkSlice (w:=4) s19_B s7_B s7_L (by decide+kernel)
theorem s19_s_22:SliceProp true s19_R s19_T (0xff000000ff0000,3,[0,1,2],false):=mkSlice (w:=16) s19_B s7_B s7_L (by decide+kernel)
theorem s19_s_23:SliceProp true s19_R s19_T (0xcccccccccccccccc,6,[2,4,3,0],true):=mkSlice (w:=2) s19_B s9_B s9_L (by decide+kernel)
def s19_Z:List SliceD:=[(0x3300000033000000,3,[0,2],true),(0x505000005050000,3,[1,3],false),(0xf0000000f000000,3,[0,1],true),(0xc000c000c000c0,3,[0,4],true),(0xc0c0c0c0c0c0c0c,5,[3,4,0],true),(0x505050505050505,4,[1,3,4],false),(0x5555000055550000,4,[1,3,2],false),(0x3300330033003300,4,[4,0,2],true),(0x3333333333333333,6,[2,0,3,4],false),(0xff00ff00ff00ff,6,[4,0,1,2],false),(0x5555555555555555,5,[1,3,2,4],false),(0xf0f00000f0f,4,[1,3,0],false),(0xcc00cc00cc00cc,4,[2,0,4],true),(0xf000f000f000f0,4,[0,4,1],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0xffff0000ffff,5,[3,1,2,0],false),(0xc0c0c0c0c0c0c0c0,4,[4,3,0],true),(0xff00ff00ff00ff00,5,[4,1,2,0],true),(0xf000f000f000f00,4,[4,0,1],true),(0xf0f0f0f0f0f0f0f0,5,[0,3,1,4],false),(0xf0f0f0f0f0f0f0f,7,[1,0,3,4],false),(0x3030303030303030,3,[0,3,4],false),(0xff000000ff0000,3,[0,1,2],false),(0xcccccccccccccccc,6,[2,4,3,0],true)]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=by
 intro s hs;simp only [s19_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
 · exact s19_s_11
 · exact s19_s_12
 · exact s19_s_13
 · exact s19_s_14
 · exact s19_s_15
 · exact s19_s_16
 · exact s19_s_17
 · exact s19_s_18
 · exact s19_s_19
 · exact s19_s_20
 · exact s19_s_21
 · exact s19_s_22
 · exact s19_s_23
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(9,[(0,0,1)]),(21,[]),(22,[]),(20,[(3,1,2)]),(23,[(2,1,3)]),(23,[(1,1,3)]),(23,[(0,1,3)]),(9,[(2,0,1)]),(23,[(3,1,3)]),(4,[(1,0,2)]),(4,[(2,0,2)]),(8,[(0,0,1)]),(23,[(2,1,3),(3,1,3)]),(8,[(0,0,3)])]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[],[[]],[2,6,8,10,11,12,13,14,15,18,19,21,23,24,27,29,31],[0,1,3,4,5,7,9,16,17,20,22,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[4,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x200000,0x800000,0x1000000,0x8000000,0x20000000,0x80000000]
def s19_QM:List Nat:=[1,2,8,16,32,0x80,0x200,0x10000,0x20000,0x100000,0x400000,0x2000000,0x4000000,0x10000000,0x40000000]
def s19_C16:=toC16 s19_t.cuts
def s19_K16:=toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 35 35 0x7fff 17 15 0x8000 (ofL [0x200040008001,0x200040008001,0x200040008001,0x200040008001,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s19_PM s19_QM s19_C16 s19_K16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (125,9) else (72,9)) else (bif bt v 8 then (66,9) else (59,9))) else (bif bt v 7 then (bif bt v 8 then (58,9) else (57,9)) else (bif bt v 8 then (56,9) else (54,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (53,9) else (46,9)) else (127,8)) else (bif bt v 7 then (126,8) else (92,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (91,8) else (76,8)) else (bif bt v 7 then (73,8) else (65,8))) else (bif bt v 6 then (bif bt v 7 then (64,8) else (63,8)) else (bif bt v 7 then (62,8) else (60,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (51,8) else (50,8)) else (bif bt v 7 then (44,8) else (41,8))) else (bif bt v 6 then (bif bt v 7 then (40,8) else (38,8)) else (bif bt v 7 then (27,8) else (25,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (16,8) else (10,8)) else (65543,7)) else (bif bt v 6 then (93,7) else (69,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (68,7) else (61,7)) else (bif bt v 6 then (43,7) else (42,7))) else (bif bt v 5 then (bif bt v 6 then (28,7) else (26,7)) else (bif bt v 6 then (24,7) else (23,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (21,7) else (19,7)) else (bif bt v 6 then (13,7) else (7,7))) else (bif bt v 5 then (bif bt v 6 then (6,7) else (5,7)) else (bif bt v 6 then (2,7) else (1,7)))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (20,6) else (12,6)) else (bif bt v 5 then (3,6) else (0,6))) else (bif bt v 4 then (65541,5) else (14,5))) else (bif bt v 3 then (bif bt v 4 then (11,5) else (8,5)) else (65542,4)))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65536,4) else (15,4)) else (bif bt v 3 then (9,4) else (4,4))) else (bif bt v 2 then (65544,3) else (65537,3))))
def s19s:=Packed.states g_in5 g_bank 11
def s19h:=Packed.hints s19_code
def s19_d_5:=s19s 32 [0x3c515ab49e90a1364f,0x2753b91692bb578a29,0x344bc5a4ec90e2d262,0x8d09b371dd84d93c2,0xbcdc18e11a1366b123,0x6b12da448fc23426c4,0x4c234d618e9125b0c7,0x37046897a459b831cc,0x618ed665b12348d09b,0x4784d8979b831dad4b,0x656677a5b1fb1a72f2,0x4895993cacc514ef4d,0xec7ed723f1456b727a,0xc76bd2d9e09df96da,0x6c31dafcb66267825b,0xc76c32db608639]
set_option maxHeartbeats 0 in
theorem s19_l_5:LevelN true s19_T 5 s19_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s19h 0 35 [0]) s19_cfg (LevelN_nil true s19_T 4) rfl rfl (by decide+kernel)
def s19_x_5:=toC16 s19_d_5
set_option maxHeartbeats 0 in
theorem s19_n_5:32=s19_d_5.length:=rfl
abbrev s19L6:=LevelN true s19_T 6
theorem s19g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s19_T 5 35 35 32 0x7fff 0x8000 (ofL [0x200040008001,0x200040008001,0x200040008001,0x200040008001,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s19_PM s19_QM s19_C16 s19_K16 s19_t.perms s19_x_5 Wp hs=true):s19L6 Wp:=levelStep_fast (nl:=32) (nx:=s19_x_5) hs s19_cfg s19_l_5 s19_n_5 rfl h
def s19d6_0:=s19s 40 [0xe18fcc547a22611e59,0x4c9e2d611e573c51f9,0x9b1d5373628fc6a52,0x1c7e11e1362626f08f,0x23f4851f8478fd97db,0x830570f220f00aed9,0xae79169b8573c7b84f,0x3bc5b16db85f083b83,0xb678ddb346ed962f08,0xe92a588eda63f6d11f,0xfb6a8fc2fc6e582fca,0x9e92e3f2c34e5f6d71,0x1f8fd8fc5ac6e58514,0x3529364f145204f499,0x101274ae2d700ae]
set_option maxHeartbeats 0 in
theorem s19l6_0:s19L6 s19d6_0:=s19g6 (s19h 11 35 [0x1632550c1503526]) (by decide+kernel)
def s19d6_1:=s19s 40 [0x9300ae47300bedb23f,0x12b8b5a4f95db6c7e7,0x26c9e2d62d25716931,0x916b238b584d91c5ac,0x2345a4ee2d6106571a,0x45a4ee11a2d248ee98,0x7846b6e8b49dd21c23,0x608d09b37c408d09b3,0x84dea3784684d9237a,0x234bedc23f6df17846,0xe12308d2f9dd8fceec,0x96c31c234be24611a5,0x723f08d3b92f863846,0x8468979782344bcbe7,0x7e1e611a5f6e308d2f,0xf6e71f8d48a293db94,0x8ea93dba47e7961364,0x12309b2f8a2]
set_option maxHeartbeats 0 in
theorem s19l6_1:s19L6 s19d6_1:=s19g6 (s19h 46 38 [0xc236bab8d582be652b,0xe3037ccdf33737e790,0xeb8b77595d5d85bb7c,0x636c5055b3cdb]) (by decide+kernel)
def s19d6_2:=s19s 40 [0x6c31c26cbe2461365e,0xe5e09b12f2f86384d9,0xd397c3cc26cbe13625,0xedda5f1a76eb2f9e68,0xd389897dbbc69cbe34,0x61061de5b1451d9268,0x145279598fc20d284b,0x15bc49e56628a4f1db,0x65f6f31fa488a293c5,0x91a4697dbd47e1063f,0x4b677e3f1236f72f8,0x3132d8639df96c31cf,0x3c4bcbe25e9165f0c7,0xa5f6fb2392fb7c8fd2,0x7f97c8e5bf4be47277,0x3f7011f91c982f91cb,0x387797c3bdc14bee06,56]
set_option maxHeartbeats 0 in
theorem s19l6_2:s19L6 s19d6_2:=s19g6 (s19h 81 42 [0xbe1ad800d3bdf1b3b8,0x6fccc3f16ccadadf,0x635d5fb39fe55b53cd,0xec2cfe3fa79dfbacbf,0xb7dde55b6accef9161,0xe5edf779feeed3ddc7,0x7d8031e600c393fdef,0xcd9a574ccf2ef]) (by decide+kernel)
def s19d6_3:=s19s 6 [0x1fb848f928c7c9463f,0xedc3cbe3f6e1a5f70b,7]
set_option maxHeartbeats 0 in
theorem s19l6_3:s19L6 s19d6_3:=s19g6 (s19h 1 35 [11]) (by decide+kernel)
def s19_d_6:=((s19d6_0 ++ s19d6_1) ++ (s19d6_2 ++ s19d6_3))
theorem s19_l_6:s19L6 s19_d_6:=(LevelN_append (LevelN_append s19l6_0 s19l6_1) (LevelN_append s19l6_2 s19l6_3))
def s19_x_6:=toC16 s19_d_6
set_option maxHeartbeats 0 in
theorem s19_n_6:126=s19_d_6.length:=by decide+kernel
abbrev s19L7:=LevelN true s19_T 7
theorem s19g7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s19_T 6 35 35 126 0x7fff 0x8000 (ofL [0x200040008001,0x200040008001,0x200040008001,0x200040008001,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s19_PM s19_QM s19_C16 s19_K16 s19_t.perms s19_x_6 Wp hs=true):s19L7 Wp:=levelStep_fast (nl:=126) (nx:=s19_x_6) hs s19_cfg s19_l_6 s19_n_6 rfl h
def s19d7_0:=s19s 40 [0x88ff60fc44c762263f,0xc17d2402f847a42eb8,0xbe11e40be5823cbe90,0x52f8d484797c23c234,0x8ec7e11e1365f08f1d,0x625f1db08f2fa498fc,0x82eb898fc28c7e11e2,0xc7f204c4be5a417ee4,0x2b85f7151f8838fc8d,0x8170be52e17ee302f8,0xb85d09bb85f08db85f,0x2ddc1d72fdc305f083,0xbe10608b658117c130,0x1e87e2de3f0430]
set_option maxHeartbeats 0 in
theorem s19l7_0:s19L7 s19d7_0:=s19g7 (s19h 72 35 [0x20ad3ce526581a8248,0xdd4b0617d66e5d4de7,0x5aaa5adc216a6d34b5,0x72a9057b4831062613,0x90924aa46b1d22ab03,0x2897]) (by decide+kernel)
def s19d7_1:=s19s 40 [0x7e084c4bee2e3fbc3f,0x363f7191f8808fc9b4,0xbb02d8c605f2cc0bee,0x7841f901fb01312f8e,0xa15cf1c5e78e3f4951,0x8d2f9620571850be58,0xf960832f9609b2f960,0x2c79e571db2c571511,0x1f8848fdc7c7ee3a3f,0x8040aee463f7211f96,0xd26c7e3fa3f083205f,0xea97c6a6017c236017,0x32017c26e017e00]
set_option maxHeartbeats 0 in
theorem s19l7_1:s19L7 s19d7_1:=s19g7 (s19h 79 54 [0x52b77f996d4bfa9fb0,0xeda777598b41f93fda,0xff45ed9f54c9e1f1ee,0x931f5ec3fbcfb010fa,0xe876696023f23011b8,0xb0f4ff175eecbd65fe,0xb75b58be78b012ba9c,0x9bcde4025f6]) (by decide+kernel)
def s19d7_2:=s19s 40 [0x1a5f1db8057803b25f,0xa528fc234c44be93e1,0x7e2d611a5716b08d2f,0x708d1692f8b58dc5ac,0x84d93c5a46e11a2d25,0xbe35211a4f09b1f846,0x4697c234f17c20c234,0x7c234917d304697e20,0x34c17c704697c23751,0x23b3d11f8d484197c2,0x1fa4e8fc6a44c49e7a,0xea93cf2c7e94e3f08d,0xe9523f0831d52f84d8,0xd9e2f84184d97dc947,0x2fa609b2fc409b2f84,0x4d92]
set_option maxHeartbeats 0 in
theorem s19l7_2:s19L7 s19d7_2:=s19g7 (s19h 126 78 [0x1ad78a1a9d44e62a58,0xace695765c0d457ac1,0xa56b7ddda9abb39fb6,0x552625c9226ad2355e,0xcf1ebce532cf3361bb,0xe506377cef9f54726a,0x7cca5f223c7e7e63e3,0x44457b4821f315b320,0xcd862f929484926c2a,0xe191c6cf0b8f3b673a,0xf8f86ef9decc0]) (by decide+kernel)
def s19d7_3:=s19s 40 [0x305f1c1365f09bd45f,0x6c4c49e3b61364f09b,0x83245d1a71f9878fc2,0xb63820cb61063b25d0,0xf1451f9e98fc20c75c,0x8ed84197dc9c5e28a2,0x54c7e2463f0831312f,0x7e9563f0c71d8638fc,0xe63f7291f8978fc42c,0xf72b1f8aa8fc2547e1,0x91fb968fc9bc7e62e3,0x9e48fd2bc7e95a3f23,0x3f7311fb978fc6182f,0xe66]
set_option maxHeartbeats 0 in
theorem s19l7_3:s19L7 s19d7_3:=s19g7 (s19h 126 93 [0xedd33645f31c73936b,0xb8079e274aa60a4b3a,0x97900f9c0d807be01e,0x291248101c95f9f2ff,0xb3e4038f00dbc040f3,0xba04270107cc404171,0x4cad22810bd3e584d0,0x88e4810fc04370105d,0x63e018b9f8fff1e40,0x8ae602278073e01cb8,0xe601d38064e022f880,0xa01d78065e0237808c,0x70121cc047f65808ee,0x100efc03b700d3c034,0x2c048f1300f1c035f3,0x129c049f33024b99bd,0x80964096e6025789d0,0x2751812dd9025f8]) (by decide+kernel)
def s19d7_4:=s19s 40 [0x1d9ea8fd2c47ee6a3f,0x9d8fdce47ee6e3f3d5,0x1aa3f1c1aa5f73d1fb,0x6c715c3bc7e383bcbe,0x3f1f86b8fc71e795c7,0xdba08fc5c47e2da3f7,0x4b31f8ed982b8eb982,0x1fa508fd2d47ee863f,0xa48fdd1c7ee8a3f4b7,0xfdd347e2623f74b1fb,0x447e9723b4b91fba78,0x62625f7551fba98fdd,0x7ec7e3f]
set_option maxHeartbeats 0 in
theorem s19l7_4:s19L7 s19d7_4:=s19g7 (s19h 48 152 [0x4426296be184b0522,0xe4a784a56d329a591a,0x8226c2f88b5517de43,0x866991a0cc1]) (by decide+kernel)
def s19d7_5:=s19s 3 [0x5e8fd2ec7e9762625f,2]
set_option maxHeartbeats 0 in
theorem s19l7_5:s19L7 s19d7_5:=s19g7 (s19h 3 69 [0xac8]) (by decide+kernel)
def s19_d_7:=((s19d7_0 ++ (s19d7_1 ++ s19d7_2)) ++ (s19d7_3 ++ (s19d7_4 ++ s19d7_5)))
theorem s19_l_7:s19L7 s19_d_7:=(LevelN_append (LevelN_append s19l7_0 (LevelN_append s19l7_1 s19l7_2)) (LevelN_append s19l7_3 (LevelN_append s19l7_4 s19l7_5)))
def s19_x_7:=toC16 s19_d_7
set_option maxHeartbeats 0 in
theorem s19_n_7:203=s19_d_7.length:=by decide+kernel
def s19_d_8:=s19s 32 [0xf707f207e11e3f483f,0x7e587e507ec07e087,0x1f8d48fc2347f007e4,0xcf0fc20c7e1363f1d5,0xff50fc90fd30fe20f,0xe7ae3f1d91fbab8fc6,0x8eb8fcf647e607e387,0x8fcf3c7e3b63f3191f,0x98]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s19_l_8:LevelN true s19_T 8 s19_d_8:=levelStep_fast (nl:=203) (nx:=s19_x_7) (s19h 456 35 [0xa4d00c13470b43d892,0x9e168126165491d22a,0x613116a0b512401ba1,0x1283fa0c1244f43e43,0x8171894ebd0fce9285,0xa1242a7b8c5a3d0eec,0x289b168308e3dd6710,0xf7515e4993beaaa585,0xad82c8e5c412681448,0x5a7bbae0a12495a91e,0xc949c610494490eb4e,0xbe5048510e7db89098,0x9226a58a9a1b831a48,0xe3167a892051427b0c,0x229bc1258b0e211466,0x7d20b612fcc2d55f60,0x45d9606e8949243a95,0x12a4baf54b89f16c30,0x1a651250540d324885,0x568c2a66d02fb0a8a9,0x2993da0a4224a13464,0x14a543a49513a26b11,0x1fd23d04a24f89acc4,0x448a2820c0996a34a1,0x1432a41a824c1950f6,0x431867d1af85635342,0x94a0512bd3493eaa16,0x30e609249c8dc17d4,0x822938af4920a21617,0xa7f7d832ba8a292437,0x4934a2bd59c0d38644,0x189768d7f17728860d,0x4f72a504d14e497232,0xa9c19aee328494a4ad,0x4c2153c201394c0d10,0x9f25aa7f7a29b1192,0x108670e01261394]) s19_cfg s19_l_7 s19_n_7 rfl (by decide+kernel)
def s19_x_8:=toC16 s19_d_8
set_option maxHeartbeats 0 in
theorem s19_n_8:32=s19_d_8.length:=rfl
def s19_d_9:=s19s 1 [31]
set_option maxHeartbeats 0 in
theorem s19_l_9:LevelN true s19_T 9 s19_d_9:=levelStep_fast (nl:=32) (nx:=s19_x_8) (s19h 17 35 [0x24924924924f64]) s19_cfg s19_l_8 s19_n_8 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 10 := lowSearch s19_B s19_l_9 (by decide +kernel)

def s20_T:Nat:=0x1ab21ab21ab21ab2
def s20_R:List Nat:=[0,1,2,3]
def s20_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,3,11)]
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0x8888888888888888,3,[2,3],false):=mkSlice (w:=3) s20_B s1_B s1_L (by decide+kernel)
theorem s20_s_1:SliceProp true s20_R s20_T (0xff00ff00ff00ff,4,[0,2,1],false):=mkSlice (w:=0) s20_B s3_B s3_L (by decide+kernel)
theorem s20_s_2:SliceProp true s20_R s20_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s20_B s14_B s14_L (by decide+kernel)
theorem s20_s_3:SliceProp true s20_R s20_T (0xaaaaaaaaaaaaaaaa,4,[2,3,1],true):=mkSlice (w:=1) s20_B s18_B s18_L (by decide+kernel)
theorem s20_s_4:SliceProp true s20_R s20_T (0xf0f0f0f0f0f0f0f0,3,[3,1,0],true):=mkSlice (w:=4) s20_B s7_B s7_L (by decide+kernel)
theorem s20_s_5:SliceProp true s20_R s20_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s20_B s4_B s4_L (by decide+kernel)
def s20_Z:List SliceD:=[(0x8888888888888888,3,[2,3],false),(0xff00ff00ff00ff,4,[0,2,1],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xaaaaaaaaaaaaaaaa,4,[2,3,1],true),(0xf0f0f0f0f0f0f0f0,3,[3,1,0],true),(0x3333333333333333,4,[0,2,3],false)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
 · exact s20_s_0
 · exact s20_s_1
 · exact s20_s_2
 · exact s20_s_3
 · exact s20_s_4
 · exact s20_s_5
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[],[[]],[1,4,5,7,9,11,12],[0,2,3,6,8,10,13,14,15])
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[2,16,32,0x80,0x200,0x800,0x1000]
def s20_QM:List Nat:=[1,4,8,64,0x100,0x400,0x2000,0x4000,0x8000]
def s20_C16:=toC16 s20_t.cuts
def s20_K16:=toC16 (s20_t.kws.map mkKwM)
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 6 6 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s20_PM s20_QM s20_C16 s20_K16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65541,3) else (65537,3)) else (65544,2)) else (bif bt v 1 then (5,2) else (4,2)))
def s20s:=Packed.states g_in4 g_bank 11
def s20h:=Packed.hints s20_code
def s20_d_4:=s20s 1 [0x14f1f92d]
set_option maxHeartbeats 0 in
theorem s20_l_4:LevelN true s20_T 4 s20_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s20h 0 6 [0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide+kernel)
def s20_x_4:=toC16 s20_d_4
set_option maxHeartbeats 0 in
theorem s20_n_4:1=s20_d_4.length:=rfl
def s20_d_5:=s20s 4 [0x405ca0bb01f14f1f]
set_option maxHeartbeats 0 in
theorem s20_l_5:LevelN true s20_T 5 s20_d_5:=levelStep_fast (nl:=1) (nx:=s20_x_4) (s20h 6 6 [0x13cc]) s20_cfg s20_l_4 s20_n_4 rfl (by decide+kernel)
def s20_x_5:=toC16 s20_d_5
set_option maxHeartbeats 0 in
theorem s20_n_5:4=s20_d_5.length:=rfl
def s20_d_6:=s20s 1 [15]
set_option maxHeartbeats 0 in
theorem s20_l_6:LevelN true s20_T 6 s20_d_6:=levelStep_fast (nl:=4) (nx:=s20_x_5) (s20h 3 6 [37]) s20_cfg s20_l_5 s20_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T:Nat:=0x1898189818981898
def s21_R:List Nat:=[0,1,2,3]
def s21_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,7,15)]
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0xff00ff00ff00ff00,5,[0,1,2],false):=mkSlice (w:=8) s21_B s0_B s0_L (by decide+kernel)
def s21_Z:List SliceD:=[(0xff00ff00ff00ff00,5,[0,1,2],false)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s21_s_0
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[],[[]],[3,4,7,11,12],[0,1,2,5,6,8,9,10,13,14,15])
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[8,16,0x80,0x800,0x1000]
def s21_QM:List Nat:=[1,2,4,32,64,0x100,0x200,0x400,0x2000,0x4000,0x8000]
def s21_C16:=toC16 s21_t.cuts
def s21_K16:=toC16 (s21_t.kws.map mkKwM)
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 1 1 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s21_PM s21_QM s21_C16 s21_K16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (_:Nat):Nat×Nat:=(65536,65536)
def s21s:=Packed.states g_in4 g_bank 11
def s21h:=Packed.hints s21_code
def s21_d_5:=s21s 1 [15]
set_option maxHeartbeats 0 in
theorem s21_l_5:LevelN true s21_T 5 s21_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s21h 0 1 [0]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T:Nat:=0x83cc83cc83cc83cc
def s22_R:List Nat:=[0,1,2,3]
def s22_E:List (Nat×Nat×Nat):=[(0,14,15),(1,0,2),(2,8,12),(3,0,8)]
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0xff00ff00ff00ff00,4,[1,2,0],true):=mkSlice (w:=8) s22_B s4_B s4_L (by decide+kernel)
theorem s22_s_1:SliceProp true s22_R s22_T (0xa0a0a0a0a0a0a0a,3,[1,3],false):=mkSlice (w:=1) s22_B s1_B s1_L (by decide+kernel)
theorem s22_s_2:SliceProp true s22_R s22_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s22_B s14_B s14_L (by decide+kernel)
def s22_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[1,2,0],true),(0xa0a0a0a0a0a0a0a,3,[1,3],false),(0x5555555555555555,4,[1,2,3],false)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s22_s_0
 · exact s22_s_1
 · exact s22_s_2
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[],[[]],[2,3,6,7,8,9,15],[0,1,4,5,10,11,12,13,14])
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[4,8,64,0x80,0x100,0x200,0x8000]
def s22_QM:List Nat:=[1,2,16,32,0x400,0x800,0x1000,0x2000,0x4000]
def s22_C16:=toC16 s22_t.cuts
def s22_K16:=toC16 (s22_t.kws.map mkKwM)
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 3 3 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s22_PM s22_QM s22_C16 s22_K16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (_:Nat):Nat×Nat:=(65536,65536)
def s22s:=Packed.states g_in4 g_bank 11
def s22h:=Packed.hints s22_code
def s22_d_5:=s22s 1 [15]
set_option maxHeartbeats 0 in
theorem s22_l_5:LevelN true s22_T 5 s22_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s22h 0 3 [0]) s22_cfg (LevelN_nil true s22_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T:Nat:=0x2acc2acc2acc2acc
def s23_R:List Nat:=[0,1,2,3]
def s23_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s23_B s5_B s5_L (by decide+kernel)
def s23_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s23_s_0
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[],[[]],[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[4,8,64,0x80,0x200,0x800,0x2000]
def s23_QM:List Nat:=[1,2,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def s23_C16:=toC16 s23_t.cuts
def s23_K16:=toC16 (s23_t.kws.map mkKwM)
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 1 1 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s23_PM s23_QM s23_C16 s23_K16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (_:Nat):Nat×Nat:=(65536,65536)
def s23s:=Packed.states g_in4 g_bank 11
def s23h:=Packed.hints s23_code
def s23_d_4:=s23s 1 [15]
set_option maxHeartbeats 0 in
theorem s23_l_4:LevelN true s23_T 4 s23_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s23h 0 1 [0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T:Nat:=0x2828282828282828
def s24_R:List Nat:=[0,1,2]
def s24_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s24_B s1_B s1_L (by decide+kernel)
def s24_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s24_s_0
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[],[[]],[3,5],[0,1,2,4,6,7])
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[8,32]
def s24_QM:List Nat:=[1,2,4,16,64,0x80]
def s24_C16:=toC16 s24_t.cuts
def s24_K16:=toC16 (s24_t.kws.map mkKwM)
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 1 1 63 2 6 64 65 0xfff s24_PM s24_QM s24_C16 s24_K16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (_:Nat):Nat×Nat:=(65536,65536)
def s24s:=Packed.states g_in3 g_bank 11
def s24h:=Packed.hints s24_code
def s24_d_3:=s24s 1 [7]
set_option maxHeartbeats 0 in
theorem s24_l_3:LevelN true s24_T 3 s24_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s24h 0 1 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T:Nat:=0xbcbcbcbcbcbcbcbc
def s25_R:List Nat:=[0,1,2]
def s25_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
theorem s25_s_0:SliceProp true s25_R s25_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s25_B s1_B s1_L (by decide+kernel)
def s25_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=by
 intro s hs;simp only [s25_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s25_s_0
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[],[[]],[2,3,4,5,7],[0,1,6])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide+kernel)) (by decide+kernel)
def s25_PM:List Nat:=[4,8,16,32,0x80]
def s25_QM:List Nat:=[1,2,64]
def s25_C16:=toC16 s25_t.cuts
def s25_K16:=toC16 (s25_t.kws.map mkKwM)
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 1 1 7 5 3 8 0x1249 0x7fff s25_PM s25_QM s25_C16 s25_K16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (_:Nat):Nat×Nat:=(65536,65536)
def s25s:=Packed.states g_in3 g_bank 11
def s25h:=Packed.hints s25_code
def s25_d_3:=s25s 1 [7]
set_option maxHeartbeats 0 in
theorem s25_l_3:LevelN true s25_T 3 s25_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s25h 0 1 [0]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T:Nat:=0x83cccf0c83cccf0c
def s26_R:List Nat:=[0,1,2,3,4]
def s26_E:List (Nat×Nat×Nat):=[(0,30,31),(1,0,2),(2,2,6),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
theorem s26_s_0:SliceProp true s26_R s26_T (0xc0c0c0c0c0c0c0c0,4,[0,3,4],false):=mkSlice (w:=6) s26_B s25_B s25_L (by decide+kernel)
theorem s26_s_1:SliceProp true s26_R s26_T (0xff000000ff000000,4,[1,2,0],true):=mkSlice (w:=24) s26_B s4_B s4_L (by decide+kernel)
theorem s26_s_2:SliceProp true s26_R s26_T (0xaaaa0000aaaa,4,[1,3,2],false):=mkSlice (w:=1) s26_B s3_B s3_L (by decide+kernel)
theorem s26_s_3:SliceProp true s26_R s26_T (0xa0a00000a0a0000,3,[1,3],false):=mkSlice (w:=17) s26_B s1_B s1_L (by decide+kernel)
theorem s26_s_4:SliceProp true s26_R s26_T (0x4040404040404040,3,[3,4],false):=mkSlice (w:=6) s26_B s1_B s1_L (by decide+kernel)
theorem s26_s_5:SliceProp true s26_R s26_T (0x8888888888888888,5,[3,4,2],true):=mkSlice (w:=3) s26_B s0_B s0_L (by decide+kernel)
theorem s26_s_6:SliceProp true s26_R s26_T (0xa0a0a0a0a0a0a0a,4,[1,3,4],false):=mkSlice (w:=1) s26_B s4_B s4_L (by decide+kernel)
theorem s26_s_7:SliceProp true s26_R s26_T (0x555500005555,4,[1,3,2],false):=mkSlice (w:=0) s26_B s3_B s3_L (by decide+kernel)
theorem s26_s_8:SliceProp true s26_R s26_T (0xaa000000aa000000,3,[1,2],true):=mkSlice (w:=25) s26_B s1_B s1_L (by decide+kernel)
theorem s26_s_9:SliceProp true s26_R s26_T (0x505050505050505,4,[1,3,4],false):=mkSlice (w:=0) s26_B s4_B s4_L (by decide+kernel)
theorem s26_s_10:SliceProp true s26_R s26_T (0xcccccccccccccccc,6,[3,4,2,0],true):=mkSlice (w:=2) s26_B s21_B s21_L (by decide+kernel)
theorem s26_s_11:SliceProp true s26_R s26_T (0xff00ff00ff00ff00,5,[4,2,0,1],true):=mkSlice (w:=8) s26_B s23_B s23_L (by decide+kernel)
theorem s26_s_12:SliceProp true s26_R s26_T (0xffff0000ffff0000,6,[0,1,2,3],false):=mkSlice (w:=16) s26_B s22_B s22_L (by decide+kernel)
theorem s26_s_13:SliceProp true s26_R s26_T (0x5555555555555555,7,[1,2,3,4],false):=mkSlice (w:=0) s26_B s20_B s20_L (by decide+kernel)
theorem s26_s_14:SliceProp true s26_R s26_T (0x5050505050505050,4,[1,3,4],false):=mkSlice (w:=4) s26_B s24_B s24_L (by decide+kernel)
theorem s26_s_15:SliceProp true s26_R s26_T (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false):=mkSlice (w:=1) s26_B s6_B s6_L (by decide+kernel)
theorem s26_s_16:SliceProp true s26_R s26_T (0xaa00aa00aa00aa00,4,[4,2,1],true):=mkSlice (w:=9) s26_B s5_B s5_L (by decide+kernel)
def s26_Z:List SliceD:=[(0xc0c0c0c0c0c0c0c0,4,[0,3,4],false),(0xff000000ff000000,4,[1,2,0],true),(0xaaaa0000aaaa,4,[1,3,2],false),(0xa0a00000a0a0000,3,[1,3],false),(0x4040404040404040,3,[3,4],false),(0x8888888888888888,5,[3,4,2],true),(0xa0a0a0a0a0a0a0a,4,[1,3,4],false),(0x555500005555,4,[1,3,2],false),(0xaa000000aa000000,3,[1,2],true),(0x505050505050505,4,[1,3,4],false),(0xcccccccccccccccc,6,[3,4,2,0],true),(0xff00ff00ff00ff00,5,[4,2,0,1],true),(0xffff0000ffff0000,6,[0,1,2,3],false),(0x5555555555555555,7,[1,2,3,4],false),(0x5050505050505050,4,[1,3,4],false),(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false),(0xaa00aa00aa00aa00,4,[4,2,1],true)]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=by
 intro s hs;simp only [s26_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
 · exact s26_s_16
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[(0,0,3)]),(13,[(0,0,2)]),(13,[]),(5,[(0,0,2)]),(14,[]),(10,[(2,0,1)]),(15,[(3,1,2)]),(16,[]),(13,[(2,0,3)]),(15,[]),(13,[(2,0,2)]),(10,[(1,0,1)]),(10,[(3,0,1)]),(10,[(0,0,1)]),(13,[(0,0,2),(3,4,1)])]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[],[[]],[2,3,8,9,10,11,14,15,18,19,22,23,24,25,31],[0,1,4,5,6,7,12,13,16,17,20,21,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide+kernel)) (by decide+kernel)
def s26_PM:List Nat:=[4,8,0x100,0x200,0x400,0x800,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x2000000,0x80000000]
def s26_QM:List Nat:=[1,2,16,32,64,0x80,0x1000,0x2000,0x10000,0x20000,0x100000,0x200000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def s26_C16:=toC16 s26_t.cuts
def s26_K16:=toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 28 28 0x1ffff 15 17 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s26_PM s26_QM s26_C16 s26_K16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (65540,7) else (16,7)) else (17,6)) else (bif bt v 5 then (11,6) else (10,6))) else (bif bt v 4 then (15,5) else (14,5))) else (bif bt v 3 then (bif bt v 4 then (12,5) else (9,5)) else (bif bt v 4 then (4,5) else (2,5)))) else (bif bt v 2 then (bif bt v 3 then (65544,4) else (65542,4)) else (bif bt v 3 then (65541,4) else (7,4)))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (6,4) else (3,4)) else (bif bt v 3 then (1,4) else (0,4))) else (bif bt v 2 then (65537,3) else (5,3))))
def s26s:=Packed.states g_in5 g_bank 11
def s26h:=Packed.hints s26_code
def s26_d_5:=s26s 14 [0xfc9c44c4ae6324e257,0x3f75b1fc44bf2ebac8,0xeebe309f11304aeeba,0x613dd84613cf74f6c9,0x1fbb28fc6261935d8c,0x767]
set_option maxHeartbeats 0 in
theorem s26_l_5:LevelN true s26_T 5 s26_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s26h 9 28 [0x22d3fe2b11]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide+kernel)
def s26_x_5:=toC16 s26_d_5
set_option maxHeartbeats 0 in
theorem s26_n_5:14=s26_d_5.length:=rfl
def s26_d_6:=s26s 24 [0x3278be63678b64e23f,0xcbf11da4be784c4be6,0x112acbf11db4bf11da,0x747e56b10be63710bf,0x93cf24613c61ed93cf,0x626293cc6c613c61ee,0x7e9863f0d717a5f8fc,0x7a3b7711fa608fddbc,0x1dcc769]
set_option maxHeartbeats 0 in
theorem s26_l_6:LevelN true s26_T 6 s26_d_6:=levelStep_fast (nl:=14) (nx:=s26_x_5) (s26h 97 28 [0x6f17e07c6457b437f3,0x5d441d27a62172c1c6,0x712097e7e7c6271b2,0x832a669482970cae2d,0x7f3a0918b125126c91,0xb469584ae257b321c6,0xae1abf859e63c8]) s26_cfg s26_l_5 s26_n_5 rfl (by decide+kernel)
def s26_x_6:=toC16 s26_d_6
set_option maxHeartbeats 0 in
theorem s26_n_6:24=s26_d_6.length:=rfl
def s26_d_7:=s26s 15 [0xe487f107e787e76e3f,0x98d8fc7645e305e307,0x56a3f303f4c51f8e1f,0x1311f98c8fc75c7e]
set_option maxHeartbeats 0 in
theorem s26_l_7:LevelN true s26_T 7 s26_d_7:=levelStep_fast (nl:=24) (nx:=s26_x_6) (s26h 116 28 [0x1e36898da5f704b17,0x614ba78ba469f07a5d,0xe6e96c195d8f67ca60,0x57c4fcc1759502ca7e,0x5395cbf0dc21730a52,0x4a0b8d5e6d663aeb9b,0x4a59585c66d5711aaa,0xa29a56156b3a14b8a2,0]) s26_cfg s26_l_6 s26_n_6 rfl (by decide+kernel)
def s26_x_7:=toC16 s26_d_7
set_option maxHeartbeats 0 in
theorem s26_n_7:15=s26_d_7.length:=rfl
def s26_d_8:=s26s 1 [31]
set_option maxHeartbeats 0 in
theorem s26_l_8:LevelN true s26_T 8 s26_d_8:=levelStep_fast (nl:=15) (nx:=s26_x_7) (s26h 13 28 [0x1377777374f8b37]) s26_cfg s26_l_7 s26_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 9 := lowSearch s26_B s26_l_8 (by decide +kernel)

def s27_T:Nat:=0x2c802c802c802c8
def s27_R:List Nat:=[0,1,2,3]
def s27_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
theorem s27_s_0:SliceProp true s27_R s27_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s27_B s14_B s14_L (by decide+kernel)
theorem s27_s_1:SliceProp true s27_R s27_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s27_B s24_B s24_L (by decide+kernel)
def s27_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=by
 intro s hs;simp only [s27_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s27_s_0
 · exact s27_s_1
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[],[[]],[3,6,7,9],[0,1,2,4,5,8,10,11,12,13,14,15])
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide+kernel)) (by decide+kernel)
def s27_PM:List Nat:=[8,64,0x80,0x200]
def s27_QM:List Nat:=[1,2,4,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s27_C16:=toC16 s27_t.cuts
def s27_K16:=toC16 (s27_t.kws.map mkKwM)
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 2 2 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s27_PM s27_QM s27_C16 s27_K16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s27s:=Packed.states g_in4 g_bank 11
def s27h:=Packed.hints s27_code
def s27_d_3:=s27s 5 [0x21b10b1e0c71b1531e,0x1a8912e]
set_option maxHeartbeats 0 in
theorem s27_l_3:LevelN true s27_T 3 s27_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s27h 0 2 [0]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide+kernel)
def s27_x_3:=toC16 s27_d_3
set_option maxHeartbeats 0 in
theorem s27_n_3:5=s27_d_3.length:=rfl
def s27_d_4:=s27s 4 [0xd43e487d30fc41f]
set_option maxHeartbeats 0 in
theorem s27_l_4:LevelN true s27_T 4 s27_d_4:=levelStep_fast (nl:=5) (nx:=s27_x_3) (s27h 4 2 [52]) s27_cfg s27_l_3 s27_n_3 rfl (by decide+kernel)
def s27_x_4:=toC16 s27_d_4
set_option maxHeartbeats 0 in
theorem s27_n_4:4=s27_d_4.length:=rfl
def s27_d_5:=s27s 1 [15]
set_option maxHeartbeats 0 in
theorem s27_l_5:LevelN true s27_T 5 s27_d_5:=levelStep_fast (nl:=4) (nx:=s27_x_4) (s27h 2 2 [0]) s27_cfg s27_l_4 s27_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T:Nat:=0xaad8aad8aad8aad8
def s28_R:List Nat:=[0,1,2,3]
def s28_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s28_B:baseOK s28_T s28_R s28_E=true:=by decide+kernel
theorem s28_s_0:SliceProp true s28_R s28_T (0xf0f0f0f0f0f0f0f0,4,[3,1,0],true):=mkSlice (w:=4) s28_B s14_B s14_L (by decide+kernel)
def s28_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,4,[3,1,0],true)]
theorem s28_Z_ok:∀ s ∈ s28_Z,SliceProp true s28_R s28_T s:=by
 intro s hs;simp only [s28_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s28_s_0
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[],[[]],[3,4,6,7,9,11,13,15],[0,1,2,5,8,10,12,14])
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide+kernel)) (by decide+kernel)
def s28_PM:List Nat:=[8,16,64,0x80,0x200,0x800,0x2000,0x8000]
def s28_QM:List Nat:=[1,2,4,32,0x100,0x400,0x1000,0x4000]
def s28_C16:=toC16 s28_t.cuts
def s28_K16:=toC16 (s28_t.kws.map mkKwM)
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s28_PM s28_QM s28_C16 s28_K16:=mkDagCfg s28_B s28_tp (by decide+kernel)
def s28_code (_:Nat):Nat×Nat:=(65536,65536)
def s28s:=Packed.states g_in4 g_bank 11
def s28h:=Packed.hints s28_code
def s28_d_4:=s28s 1 [15]
set_option maxHeartbeats 0 in
theorem s28_l_4:LevelN true s28_T 4 s28_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s28h 0 1 [0]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T:Nat:=0x28a028a028a028a
def s29_R:List Nat:=[0,1,2,3]
def s29_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
theorem s29_B:baseOK s29_T s29_R s29_E=true:=by decide+kernel
def s29_Z:List SliceD:=[]
theorem s29_Z_ok:∀ s ∈ s29_Z,SliceProp true s29_R s29_T s:=fun _ h=>by cases h
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[],[[]],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
theorem s29_tp:TabsP true s29_R s29_T s29_t:=mkTabsP (cutsGood s29_Z_ok (by decide)) (by decide+kernel)
def s29_PM:List Nat:=[2,8,0x80,0x200]
def s29_QM:List Nat:=[1,4,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s29_C16:=toC16 s29_t.cuts
def s29_K16:=toC16 (s29_t.kws.map mkKwM)
theorem s29_cfg:DagCfg true s29_R s29_T s29_E s29_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s29_PM s29_QM s29_C16 s29_K16:=mkDagCfg s29_B s29_tp (by decide+kernel)
def s29_code (_:Nat):Nat×Nat:=(65536,65536)
def s29s:=Packed.states g_in4 g_bank 11
def s29h:=Packed.hints s29_code
def s29_d_3:=s29s 1 [15]
set_option maxHeartbeats 0 in
theorem s29_l_3:LevelN true s29_T 3 s29_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s29h 0 0 [0]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T:Nat:=0x1af2b2001af2b2
def s30_R:List Nat:=[0,1,2,3,4]
def s30_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,6,14),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s30_B:baseOK s30_T s30_R s30_E=true:=by decide+kernel
theorem s30_s_0:SliceProp true s30_R s30_T (0x88008800880088,3,[2,4],false):=mkSlice (w:=3) s30_B s1_B s1_L (by decide+kernel)
theorem s30_s_1:SliceProp true s30_R s30_T (0x3333000033330000,4,[0,2,3],false):=mkSlice (w:=16) s30_B s10_B s10_L (by decide+kernel)
theorem s30_s_2:SliceProp true s30_R s30_T (0xff000000ff,4,[0,2,1],false):=mkSlice (w:=0) s30_B s3_B s3_L (by decide+kernel)
theorem s30_s_3:SliceProp true s30_R s30_T (0xff000000ff0000,4,[0,1,2],false):=mkSlice (w:=16) s30_B s14_B s14_L (by decide+kernel)
theorem s30_s_4:SliceProp true s30_R s30_T (0x5050505050505050,3,[4,1,3],true):=mkSlice (w:=4) s30_B s7_B s7_L (by decide+kernel)
theorem s30_s_5:SliceProp true s30_R s30_T (0x8888888888888888,4,[2,3,4],false):=mkSlice (w:=3) s30_B s14_B s14_L (by decide+kernel)
theorem s30_s_6:SliceProp true s30_R s30_T (0x3333333333333333,5,[0,2,3,4],false):=mkSlice (w:=0) s30_B s16_B s16_L (by decide+kernel)
theorem s30_s_7:SliceProp true s30_R s30_T (0xaa00aa00aa00aa,4,[2,4,1],true):=mkSlice (w:=1) s30_B s18_B s18_L (by decide+kernel)
theorem s30_s_8:SliceProp true s30_R s30_T (0x33003300330033,4,[0,2,4],false):=mkSlice (w:=0) s30_B s4_B s4_L (by decide+kernel)
theorem s30_s_9:SliceProp true s30_R s30_T (0xa0a0a0a0a0a0a0a,3,[3,1,4],true):=mkSlice (w:=1) s30_B s7_B s7_L (by decide+kernel)
theorem s30_s_10:SliceProp true s30_R s30_T (0xaaaaaaaaaaaaaaaa,5,[4,3,1,2],true):=mkSlice (w:=1) s30_B s28_B s28_L (by decide+kernel)
theorem s30_s_11:SliceProp true s30_R s30_T (0x5555555555555555,4,[2,3,1,4],false):=mkSlice (w:=0) s30_B s29_B s29_L (by decide+kernel)
theorem s30_s_12:SliceProp true s30_R s30_T (0xf0f0f0f0f0f0f0f,4,[0,4,1,3],false):=mkSlice (w:=0) s30_B s29_B s29_L (by decide+kernel)
theorem s30_s_13:SliceProp true s30_R s30_T (0xcccccccccccccccc,6,[0,2,3,4],false):=mkSlice (w:=2) s30_B s27_B s27_L (by decide+kernel)
theorem s30_s_14:SliceProp true s30_R s30_T (0xff00ff00ff00ff,7,[0,1,2,4],false):=mkSlice (w:=0) s30_B s20_B s20_L (by decide+kernel)
theorem s30_s_15:SliceProp true s30_R s30_T (0xf000f000f000f0,3,[4,1,0],true):=mkSlice (w:=4) s30_B s7_B s7_L (by decide+kernel)
def s30_Z:List SliceD:=[(0x88008800880088,3,[2,4],false),(0x3333000033330000,4,[0,2,3],false),(0xff000000ff,4,[0,2,1],false),(0xff000000ff0000,4,[0,1,2],false),(0x5050505050505050,3,[4,1,3],true),(0x8888888888888888,4,[2,3,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0xaa00aa00aa00aa,4,[2,4,1],true),(0x33003300330033,4,[0,2,4],false),(0xa0a0a0a0a0a0a0a,3,[3,1,4],true),(0xaaaaaaaaaaaaaaaa,5,[4,3,1,2],true),(0x5555555555555555,4,[2,3,1,4],false),(0xf0f0f0f0f0f0f0f,4,[0,4,1,3],false),(0xcccccccccccccccc,6,[0,2,3,4],false),(0xff00ff00ff00ff,7,[0,1,2,4],false),(0xf000f000f000f0,3,[4,1,0],true)]
theorem s30_Z_ok:∀ s ∈ s30_Z,SliceProp true s30_R s30_T s:=by
 intro s hs;simp only [s30_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s30_s_0
 · exact s30_s_1
 · exact s30_s_2
 · exact s30_s_3
 · exact s30_s_4
 · exact s30_s_5
 · exact s30_s_6
 · exact s30_s_7
 · exact s30_s_8
 · exact s30_s_9
 · exact s30_s_10
 · exact s30_s_11
 · exact s30_s_12
 · exact s30_s_13
 · exact s30_s_14
 · exact s30_s_15
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[(2,0,2)]),(14,[]),(14,[(0,0,2)]),(15,[]),(14,[(0,0,2),(3,4,1)]),(13,[(3,1,3)]),(13,[(0,1,3)])]
def s30_t:Tabs:=(s30_C.map (mkCut true s30_Z),[],[[]],[1,4,5,7,9,12,13,14,15,17,19,20],[0,2,3,6,8,10,11,16,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp:TabsP true s30_R s30_T s30_t:=mkTabsP (cutsGood s30_Z_ok (by decide+kernel)) (by decide+kernel)
def s30_PM:List Nat:=[2,16,32,0x80,0x200,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000]
def s30_QM:List Nat:=[1,4,8,64,0x100,0x400,0x800,0x10000,0x40000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s30_C16:=toC16 s30_t.cuts
def s30_K16:=toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg:DagCfg true s30_R s30_T s30_E s30_t 21 21 0xfffff 12 20 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s30_PM s30_QM s30_C16 s30_K16:=mkDagCfg s30_B s30_tp (by decide+kernel)
def s30_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (65539,7) else (17,7)) else (34,6)) else (bif bt v 5 then (33,6) else (23,6))) else (bif bt v 4 then (bif bt v 5 then (21,6) else (16,6)) else (bif bt v 5 then (15,6) else (8,6)))) else (bif bt v 3 then (bif bt v 4 then (14,5) else (13,5)) else (bif bt v 4 then (3,5) else (2,5)))) else (bif bt v 2 then (bif bt v 3 then (65542,4) else (65541,4)) else (bif bt v 3 then (12,4) else (11,4)))) else (bif bt v 1 then (bif bt v 2 then (65544,3) else (65537,3)) else (bif bt v 2 then (9,3) else (4,3))))
def s30s:=Packed.states g_in5 g_bank 11
def s30h:=Packed.hints s30_code
def s30_d_4:=s30s 2 [0x131dddc8e22aeea55]
set_option maxHeartbeats 0 in
theorem s30_l_4:LevelN true s30_T 4 s30_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s30h 0 21 [0]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide+kernel)
def s30_x_4:=toC16 s30_d_4
set_option maxHeartbeats 0 in
theorem s30_n_4:2=s30_d_4.length:=rfl
def s30_d_5:=s30s 24 [0x4ba22a562551156056,0xf92b95898e974f7cac,0x47e4ba22a3f2551151,0x1531d2b9ef88a95cc7,0xae22aef25711504561,0xec95c454615c455dec,0xe22a5711577d2b88a8,0x8abc195c455e04aeef,0xdde247ef0e3f7851f0,0x98e3778d17bc58]
set_option maxHeartbeats 0 in
theorem s30_l_5:LevelN true s30_T 5 s30_d_5:=levelStep_fast (nl:=2) (nx:=s30_x_4) (s30h 13 21 [0x80942320409]) s30_cfg s30_l_4 s30_n_4 rfl (by decide+kernel)
def s30_x_5:=toC16 s30_d_5
set_option maxHeartbeats 0 in
theorem s30_n_5:24=s30_d_5.length:=rfl
abbrev s30L6:=LevelN true s30_T 6
theorem s30g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s30_T 5 21 21 24 0xfffff 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s30_PM s30_QM s30_C16 s30_K16 s30_t.perms s30_x_5 Wp hs=true):s30L6 Wp:=levelStep_fast (nl:=24) (nx:=s30_x_5) hs s30_cfg s30_l_5 s30_n_5 rfl h
def s30d6_0:=s30s 40 [0x453d81792047e46e3f,0x5d14f1f92f9588a797,0xa8a795c7e47a29e3f2,0x4be7be29e5f1151b88,0xa797c10a797853cc7,0xfa1b861e8a78ec97c6,0x5f30d605e78f17de17,0x3f3111eb01d92f8c60,0xf8469f093de447e94a,0xa8fd29c7e7a23f7931,0x47e56a3aa4f3cb1bbc,0x7c63f4831fbcb8fd2a,0x3f3db1fa578fd2b47e,0xf547e962]
set_option maxHeartbeats 0 in
theorem s30l6_0:s30L6 s30d6_0:=s30g6 (s30h 74 21 [0x4aabb88e33a8d853f9,0xca39a53f6da6e80c2a,0x23e310be54aa132b6b,0x31393fe100300c9250,0xfc0800c9]) (by decide+kernel)
def s30d6_1:=s30s 9 [0xec95a93de6c7ef323f,0x3de747e96a374b31f9,0xf3e3d4b71f8eb9f09]
set_option maxHeartbeats 0 in
theorem s30l6_1:s30L6 s30d6_1:=s30g6 (s30h 16 43 [0x4202c0262a083c]) (by decide+kernel)
def s30_d_6:=(s30d6_0 ++ s30d6_1)
theorem s30_l_6:s30L6 s30_d_6:=(LevelN_append s30l6_0 s30l6_1)
def s30_x_6:=toC16 s30_d_6
set_option maxHeartbeats 0 in
theorem s30_n_6:49=s30_d_6.length:=by decide+kernel
def s30_d_7:=s30s 18 [0xe087e29e3fb83f483f,0xa91f8468fcc347ec07,0xf9db8fc26c7e3aa3f1,0xe56a3f1d91f8c1f9e1,0x1d71f9f08fcf647]
set_option maxHeartbeats 0 in
theorem s30_l_7:LevelN true s30_T 7 s30_d_7:=levelStep_fast (nl:=49) (nx:=s30_x_6) (s30h 105 21 [0x46b54d0e72eb2d6d0e,0xd09b5a255f20d10f1,0xb4734f98c77173c54d,0x3ed82cb124abef27d1,0x36f4163a58f17b28d1,0x55b6b129d29afad6c4,0x65a978aecd38c554c2,0x128]) s30_cfg s30_l_6 s30_n_6 rfl (by decide+kernel)
def s30_x_7:=toC16 s30_d_7
set_option maxHeartbeats 0 in
theorem s30_n_7:18=s30_d_7.length:=rfl
def s30_d_8:=s30s 1 [31]
set_option maxHeartbeats 0 in
theorem s30_l_8:LevelN true s30_T 8 s30_d_8:=levelStep_fast (nl:=18) (nx:=s30_x_7) (s30h 12 21 [0x1b6db4eb65a]) s30_cfg s30_l_7 s30_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 9 := lowSearch s30_B s30_l_8 (by decide +kernel)

def s31_T:Nat:=0x8380838083808380
def s31_R:List Nat:=[0,1,2,3]
def s31_E:List (Nat×Nat×Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem s31_B:baseOK s31_T s31_R s31_E=true:=by decide+kernel
theorem s31_s_0:SliceProp true s31_R s31_T (0xff00ff00ff00ff00,4,[1,2,0],true):=mkSlice (w:=8) s31_B s4_B s4_L (by decide+kernel)
def s31_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[1,2,0],true)]
theorem s31_Z_ok:∀ s ∈ s31_Z,SliceProp true s31_R s31_T s:=by
 intro s hs;simp only [s31_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s31_s_0
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s31_t:Tabs:=(s31_C.map (mkCut true s31_Z),[],[[]],[7,8,9,15],[0,1,2,3,4,5,6,10,11,12,13,14])
theorem s31_tp:TabsP true s31_R s31_T s31_t:=mkTabsP (cutsGood s31_Z_ok (by decide+kernel)) (by decide+kernel)
def s31_PM:List Nat:=[0x80,0x100,0x200,0x8000]
def s31_QM:List Nat:=[1,2,4,8,16,32,64,0x400,0x800,0x1000,0x2000,0x4000]
def s31_C16:=toC16 s31_t.cuts
def s31_K16:=toC16 (s31_t.kws.map mkKwM)
theorem s31_cfg:DagCfg true s31_R s31_T s31_E s31_t 1 1 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s31_PM s31_QM s31_C16 s31_K16:=mkDagCfg s31_B s31_tp (by decide+kernel)
def s31_code (_:Nat):Nat×Nat:=(65536,65536)
def s31s:=Packed.states g_in4 g_bank 11
def s31h:=Packed.hints s31_code
def s31_d_4:=s31s 1 [15]
set_option maxHeartbeats 0 in
theorem s31_l_4:LevelN true s31_T 4 s31_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s31h 0 1 [0]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T:Nat:=0x1a001a001a001a
def s32_R:List Nat:=[0,1,2,3]
def s32_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s32_B:baseOK s32_T s32_R s32_E=true:=by decide+kernel
theorem s32_s_0:SliceProp true s32_R s32_T (0xff00ff00ff00ff,4,[0,1,2],false):=mkSlice (w:=0) s32_B s14_B s14_L (by decide+kernel)
def s32_Z:List SliceD:=[(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s32_Z_ok:∀ s ∈ s32_Z,SliceProp true s32_R s32_T s:=by
 intro s hs;simp only [s32_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s32_s_0
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s32_t:Tabs:=(s32_C.map (mkCut true s32_Z),[],[[]],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
theorem s32_tp:TabsP true s32_R s32_T s32_t:=mkTabsP (cutsGood s32_Z_ok (by decide+kernel)) (by decide+kernel)
def s32_PM:List Nat:=[2,8,16]
def s32_QM:List Nat:=[1,4,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s32_C16:=toC16 s32_t.cuts
def s32_K16:=toC16 (s32_t.kws.map mkKwM)
theorem s32_cfg:DagCfg true s32_R s32_T s32_E s32_t 1 1 0x1fff 3 13 0x2000 0x4002001 0x7fffffffff s32_PM s32_QM s32_C16 s32_K16:=mkDagCfg s32_B s32_tp (by decide+kernel)
def s32_code (_:Nat):Nat×Nat:=(65536,65536)
def s32s:=Packed.states g_in4 g_bank 11
def s32h:=Packed.hints s32_code
def s32_d_4:=s32s 1 [15]
set_option maxHeartbeats 0 in
theorem s32_l_4:LevelN true s32_T 4 s32_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s32h 0 1 [0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T:Nat:=0x1efe1efe1efe1efe
def s33_R:List Nat:=[0,1,2,3]
def s33_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
theorem s33_B:baseOK s33_T s33_R s33_E=true:=by decide+kernel
theorem s33_s_0:SliceProp true s33_R s33_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s33_B s11_B s11_L (by decide+kernel)
def s33_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s33_Z_ok:∀ s ∈ s33_Z,SliceProp true s33_R s33_T s:=by
 intro s hs;simp only [s33_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s33_s_0
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s33_t:Tabs:=(s33_C.map (mkCut true s33_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
theorem s33_tp:TabsP true s33_R s33_T s33_t:=mkTabsP (cutsGood s33_Z_ok (by decide+kernel)) (by decide+kernel)
def s33_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def s33_QM:List Nat:=[1,0x100,0x2000,0x4000,0x8000]
def s33_C16:=toC16 s33_t.cuts
def s33_K16:=toC16 (s33_t.kws.map mkKwM)
theorem s33_cfg:DagCfg true s33_R s33_T s33_E s33_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff s33_PM s33_QM s33_C16 s33_K16:=mkDagCfg s33_B s33_tp (by decide+kernel)
def s33_code (_:Nat):Nat×Nat:=(65536,65536)
def s33s:=Packed.states g_in4 g_bank 11
def s33h:=Packed.hints s33_code
def s33_d_4:=s33s 1 [15]
set_option maxHeartbeats 0 in
theorem s33_l_4:LevelN true s33_T 4 s33_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s33h 0 1 [0]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T:Nat:=0xa8aca8aca8aca8ac
def s34_R:List Nat:=[0,1,2,3]
def s34_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s34_B:baseOK s34_T s34_R s34_E=true:=by decide+kernel
def s34_Z:List SliceD:=[]
theorem s34_Z_ok:∀ s ∈ s34_Z,SliceProp true s34_R s34_T s:=fun _ h=>by cases h
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s34_t:Tabs:=(s34_C.map (mkCut true s34_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
theorem s34_tp:TabsP true s34_R s34_T s34_t:=mkTabsP (cutsGood s34_Z_ok (by decide)) (by decide+kernel)
def s34_PM:List Nat:=[4,8,32,0x80,0x800,0x2000,0x8000]
def s34_QM:List Nat:=[1,2,16,64,0x100,0x200,0x400,0x1000,0x4000]
def s34_C16:=toC16 s34_t.cuts
def s34_K16:=toC16 (s34_t.kws.map mkKwM)
theorem s34_cfg:DagCfg true s34_R s34_T s34_E s34_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s34_PM s34_QM s34_C16 s34_K16:=mkDagCfg s34_B s34_tp (by decide+kernel)
def s34_code (_:Nat):Nat×Nat:=(65536,65536)
def s34s:=Packed.states g_in4 g_bank 11
def s34h:=Packed.hints s34_code
def s34_d_3:=s34s 1 [15]
set_option maxHeartbeats 0 in
theorem s34_l_3:LevelN true s34_T 3 s34_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s34h 0 0 [0]) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 4 := lowSearch s34_B s34_l_3 (by decide +kernel)

def s35_T:Nat:=0x888388f0888388f0
def s35_R:List Nat:=[0,1,2,3,4]
def s35_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s35_B:baseOK s35_T s35_R s35_E=true:=by decide+kernel
theorem s35_s_0:SliceProp true s35_R s35_T (0x22002200220022,3,[2,4],false):=mkSlice (w:=1) s35_B s1_B s1_L (by decide+kernel)
theorem s35_s_1:SliceProp true s35_R s35_T (0x3333333333333333,4,[2,4,3],false):=mkSlice (w:=0) s35_B s10_B s10_L (by decide+kernel)
theorem s35_s_2:SliceProp true s35_R s35_T (0xf0f00000f0f0000,4,[1,3,0],true):=mkSlice (w:=16) s35_B s4_B s4_L (by decide+kernel)
theorem s35_s_3:SliceProp true s35_R s35_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false):=mkSlice (w:=1) s35_B s12_B s12_L (by decide+kernel)
theorem s35_s_4:SliceProp true s35_R s35_T (0xa0a00000a0a0000,3,[1,3],true):=mkSlice (w:=17) s35_B s1_B s1_L (by decide+kernel)
theorem s35_s_5:SliceProp true s35_R s35_T (0x55005500550055,4,[2,1,4],false):=mkSlice (w:=0) s35_B s14_B s14_L (by decide+kernel)
theorem s35_s_6:SliceProp true s35_R s35_T (0xff00ff00ff00ff,6,[0,2,1,4],false):=mkSlice (w:=0) s35_B s22_B s22_L (by decide+kernel)
theorem s35_s_7:SliceProp true s35_R s35_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false):=mkSlice (w:=0) s35_B s31_B s31_L (by decide+kernel)
theorem s35_s_8:SliceProp true s35_R s35_T (0xff000000ff0000,4,[1,2,0],true):=mkSlice (w:=16) s35_B s4_B s4_L (by decide+kernel)
theorem s35_s_9:SliceProp true s35_R s35_T (0xffff0000ffff0000,5,[2,3,1,0],true):=mkSlice (w:=16) s35_B s33_B s33_L (by decide+kernel)
theorem s35_s_10:SliceProp true s35_R s35_T (0xaaaa0000aaaa,3,[1,2,3],false):=mkSlice (w:=1) s35_B s7_B s7_L (by decide+kernel)
theorem s35_s_11:SliceProp true s35_R s35_T (0x5555555555555555,5,[2,1,4,3],false):=mkSlice (w:=0) s35_B s32_B s32_L (by decide+kernel)
theorem s35_s_12:SliceProp true s35_R s35_T (0xcccccccccccccccc,4,[0,2,3,4],false):=mkSlice (w:=2) s35_B s34_B s34_L (by decide+kernel)
def s35_Z:List SliceD:=[(0x22002200220022,3,[2,4],false),(0x3333333333333333,4,[2,4,3],false),(0xf0f00000f0f0000,4,[1,3,0],true),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0xa0a00000a0a0000,3,[1,3],true),(0x55005500550055,4,[2,1,4],false),(0xff00ff00ff00ff,6,[0,2,1,4],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0xff000000ff0000,4,[1,2,0],true),(0xffff0000ffff0000,5,[2,3,1,0],true),(0xaaaa0000aaaa,3,[1,2,3],false),(0x5555555555555555,5,[2,1,4,3],false),(0xcccccccccccccccc,4,[0,2,3,4],false)]
theorem s35_Z_ok:∀ s ∈ s35_Z,SliceProp true s35_R s35_T s:=by
 intro s hs;simp only [s35_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s35_s_0
 · exact s35_s_1
 · exact s35_s_2
 · exact s35_s_3
 · exact s35_s_4
 · exact s35_s_5
 · exact s35_s_6
 · exact s35_s_7
 · exact s35_s_8
 · exact s35_s_9
 · exact s35_s_10
 · exact s35_s_11
 · exact s35_s_12
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[])]
def s35_t:Tabs:=(s35_C.map (mkCut true s35_Z),[],[[]],[4,5,6,7,11,15,16,17,23,27,31],[0,1,2,3,8,9,10,12,13,14,18,19,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s35_tp:TabsP true s35_R s35_T s35_t:=mkTabsP (cutsGood s35_Z_ok (by decide+kernel)) (by decide+kernel)
def s35_PM:List Nat:=[16,32,64,0x80,0x800,0x8000,0x10000,0x20000,0x800000,0x8000000,0x80000000]
def s35_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s35_C16:=toC16 s35_t.cuts
def s35_K16:=toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg:DagCfg true s35_R s35_T s35_E s35_t 13 13 0x1fffff 11 21 0x200000 (ofL [0x40000200001,0x200001000008,0x1000008000040,0x40000200]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s35_PM s35_QM s35_C16 s35_K16:=mkDagCfg s35_B s35_tp (by decide+kernel)
def s35_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65544,3) else (65537,3)) else (bif bt v 2 then (11,3) else (2,3))) else (bif bt v 1 then (65541,2) else (4,2)))
def s35s:=Packed.states g_in5 g_bank 11
def s35h:=Packed.hints s35_code
def s35_d_5:=s35s 2 [0x487ae5c083485c]
set_option maxHeartbeats 0 in
theorem s35_l_5:LevelN true s35_T 5 s35_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s35h 2 13 [0]) s35_cfg (LevelN_nil true s35_T 4) rfl rfl (by decide+kernel)
def s35_x_5:=toC16 s35_d_5
set_option maxHeartbeats 0 in
theorem s35_n_5:2=s35_d_5.length:=rfl
def s35_d_6:=s35s 3 [0xf5c7e1063f483e]
set_option maxHeartbeats 0 in
theorem s35_l_6:LevelN true s35_T 6 s35_d_6:=levelStep_fast (nl:=2) (nx:=s35_x_5) (s35h 10 13 [0x11a91a50c7]) s35_cfg s35_l_5 s35_n_5 rfl (by decide+kernel)
def s35_x_6:=toC16 s35_d_6
set_option maxHeartbeats 0 in
theorem s35_n_6:3=s35_d_6.length:=rfl
def s35_d_7:=s35s 1 [31]
set_option maxHeartbeats 0 in
theorem s35_l_7:LevelN true s35_T 7 s35_d_7:=levelStep_fast (nl:=3) (nx:=s35_x_6) (s35h 3 13 [0x99f]) s35_cfg s35_l_6 s35_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 8 := lowSearch s35_B s35_l_7 (by decide +kernel)

def s36_T:Nat:=0x8380cf008380cf00
def s36_R:List Nat:=[0,1,2,3,4]
def s36_E:List (Nat×Nat×Nat):=[(0,22,23),(1,12,14),(2,8,12),(3,0,8),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s36_B:baseOK s36_T s36_R s36_E=true:=by decide+kernel
theorem s36_s_0:SliceProp true s36_R s36_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false):=mkSlice (w:=1) s36_B s8_B s8_L (by decide+kernel)
def s36_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false)]
theorem s36_Z_ok:∀ s ∈ s36_Z,SliceProp true s36_R s36_T s:=by
 intro s hs;simp only [s36_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s36_s_0
def s36_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s36_t:Tabs:=(s36_C.map (mkCut true s36_Z),[],[[]],[8,9,10,11,14,15,23,24,25,31],[0,1,2,3,4,5,6,7,12,13,16,17,18,19,20,21,22,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s36_tp:TabsP true s36_R s36_T s36_t:=mkTabsP (cutsGood s36_Z_ok (by decide+kernel)) (by decide+kernel)
def s36_PM:List Nat:=[0x100,0x200,0x400,0x800,0x4000,0x8000,0x800000,0x1000000,0x2000000,0x80000000]
def s36_QM:List Nat:=[1,2,4,8,16,32,64,0x80,0x1000,0x2000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def s36_C16:=toC16 s36_t.cuts
def s36_K16:=toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg:DagCfg true s36_R s36_T s36_E s36_t 1 1 0x3fffff 10 22 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x40000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s36_PM s36_QM s36_C16 s36_K16:=mkDagCfg s36_B s36_tp (by decide+kernel)
def s36_code (_:Nat):Nat×Nat:=(65536,65536)
def s36s:=Packed.states g_in5 g_bank 11
def s36h:=Packed.hints s36_code
def s36_d_6:=s36s 1 [31]
set_option maxHeartbeats 0 in
theorem s36_l_6:LevelN true s36_T 6 s36_d_6:=levelStep_fast (nl:=0) (nx:=[]) (s36h 0 1 [0]) s36_cfg (LevelN_nil true s36_T 5) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 7 := lowSearch s36_B s36_l_6 (by decide +kernel)

def s37_T:Nat:=0x8888f3f08888f3f0
def s37_R:List Nat:=[0,1,2,3,4]
def s37_E:List (Nat×Nat×Nat):=[(0,18,19),(1,8,10),(2,0,4),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s37_B:baseOK s37_T s37_R s37_E=true:=by decide+kernel
theorem s37_s_0:SliceProp true s37_R s37_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false):=mkSlice (w:=1) s37_B s15_B s15_L (by decide+kernel)
def s37_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false)]
theorem s37_Z_ok:∀ s ∈ s37_Z,SliceProp true s37_R s37_T s:=by
 intro s hs;simp only [s37_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s37_s_0
def s37_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s37_t:Tabs:=(s37_C.map (mkCut true s37_Z),[],[[]],[4,5,6,7,8,9,12,13,14,15,19,23,27,31],[0,1,2,3,10,11,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s37_tp:TabsP true s37_R s37_T s37_t:=mkTabsP (cutsGood s37_Z_ok (by decide+kernel)) (by decide+kernel)
def s37_PM:List Nat:=[16,32,64,0x80,0x100,0x200,0x1000,0x2000,0x4000,0x8000,0x80000,0x800000,0x8000000,0x80000000]
def s37_QM:List Nat:=[1,2,4,8,0x400,0x800,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s37_C16:=toC16 s37_t.cuts
def s37_K16:=toC16 (s37_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s37_cfg:DagCfg true s37_R s37_T s37_E s37_t 1 1 0x3ffff 14 18 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s37_PM s37_QM s37_C16 s37_K16:=mkDagCfg s37_B s37_tp (by decide+kernel)
def s37_code (_:Nat):Nat×Nat:=(65536,65536)
def s37s:=Packed.states g_in5 g_bank 11
def s37h:=Packed.hints s37_code
def s37_d_5:=s37s 1 [31]
set_option maxHeartbeats 0 in
theorem s37_l_5:LevelN true s37_T 5 s37_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s37h 0 1 [0]) s37_cfg (LevelN_nil true s37_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 6 := lowSearch s37_B s37_l_5 (by decide +kernel)

def s38_T:Nat:=0xabccabccabccabcc
def s38_R:List Nat:=[0,1,2,3]
def s38_E:List (Nat×Nat×Nat):=[(0,10,11),(1,0,2),(2,8,12),(3,0,8)]
theorem s38_B:baseOK s38_T s38_R s38_E=true:=by decide+kernel
theorem s38_s_0:SliceProp true s38_R s38_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s38_B s25_B s25_L (by decide+kernel)
def s38_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s38_Z_ok:∀ s ∈ s38_Z,SliceProp true s38_R s38_T s:=by
 intro s hs;simp only [s38_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s38_s_0
def s38_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s38_t:Tabs:=(s38_C.map (mkCut true s38_Z),[],[[]],[2,3,6,7,8,9,11,13,15],[0,1,4,5,10,12,14])
theorem s38_tp:TabsP true s38_R s38_T s38_t:=mkTabsP (cutsGood s38_Z_ok (by decide+kernel)) (by decide+kernel)
def s38_PM:List Nat:=[4,8,64,0x80,0x100,0x200,0x800,0x2000,0x8000]
def s38_QM:List Nat:=[1,2,16,32,0x400,0x1000,0x4000]
def s38_C16:=toC16 s38_t.cuts
def s38_K16:=toC16 (s38_t.kws.map mkKwM)
theorem s38_cfg:DagCfg true s38_R s38_T s38_E s38_t 1 1 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s38_PM s38_QM s38_C16 s38_K16:=mkDagCfg s38_B s38_tp (by decide+kernel)
def s38_code (_:Nat):Nat×Nat:=(65536,65536)
def s38s:=Packed.states g_in4 g_bank 11
def s38h:=Packed.hints s38_code
def s38_d_4:=s38s 1 [15]
set_option maxHeartbeats 0 in
theorem s38_l_4:LevelN true s38_T 4 s38_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s38h 0 1 [0]) s38_cfg (LevelN_nil true s38_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 5 := lowSearch s38_B s38_l_4 (by decide +kernel)

def s39_T:Nat:=0x8aa08aa08aa08aa0
def s39_R:List Nat:=[0,1,2,3]
def s39_E:List (Nat×Nat×Nat):=[(0,4,5),(1,13,15),(2,1,5),(3,1,9)]
theorem s39_B:baseOK s39_T s39_R s39_E=true:=by decide+kernel
theorem s39_s_0:SliceProp true s39_R s39_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s39_B s24_B s24_L (by decide+kernel)
def s39_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3],false)]
theorem s39_Z_ok:∀ s ∈ s39_Z,SliceProp true s39_R s39_T s:=by
 intro s hs;simp only [s39_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s39_s_0
def s39_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s39_t:Tabs:=(s39_C.map (mkCut true s39_Z),[],[[]],[5,7,9,11,15],[0,1,2,3,4,6,8,10,12,13,14])
theorem s39_tp:TabsP true s39_R s39_T s39_t:=mkTabsP (cutsGood s39_Z_ok (by decide+kernel)) (by decide+kernel)
def s39_PM:List Nat:=[32,0x80,0x200,0x800,0x8000]
def s39_QM:List Nat:=[1,2,4,8,16,64,0x100,0x400,0x1000,0x2000,0x4000]
def s39_C16:=toC16 s39_t.cuts
def s39_K16:=toC16 (s39_t.kws.map mkKwM)
theorem s39_cfg:DagCfg true s39_R s39_T s39_E s39_t 1 1 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s39_PM s39_QM s39_C16 s39_K16:=mkDagCfg s39_B s39_tp (by decide+kernel)
def s39_code (_:Nat):Nat×Nat:=(65536,65536)
def s39s:=Packed.states g_in4 g_bank 11
def s39h:=Packed.hints s39_code
def s39_d_4:=s39s 1 [15]
set_option maxHeartbeats 0 in
theorem s39_l_4:LevelN true s39_T 4 s39_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s39h 0 1 [0]) s39_cfg (LevelN_nil true s39_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 5 := lowSearch s39_B s39_l_4 (by decide +kernel)

def s40_T:Nat:=0x1aba1aba1aba1aba
def s40_R:List Nat:=[0,1,2,3]
def s40_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
theorem s40_B:baseOK s40_T s40_R s40_E=true:=by decide+kernel
theorem s40_s_0:SliceProp true s40_R s40_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s40_B s14_B s14_L (by decide+kernel)
def s40_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s40_Z_ok:∀ s ∈ s40_Z,SliceProp true s40_R s40_T s:=by
 intro s hs;simp only [s40_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s40_s_0
def s40_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s40_t:Tabs:=(s40_C.map (mkCut true s40_Z),[],[[]],[1,3,4,5,7,9,11,12],[0,2,6,8,10,13,14,15])
theorem s40_tp:TabsP true s40_R s40_T s40_t:=mkTabsP (cutsGood s40_Z_ok (by decide+kernel)) (by decide+kernel)
def s40_PM:List Nat:=[2,8,16,32,0x80,0x200,0x800,0x1000]
def s40_QM:List Nat:=[1,4,64,0x100,0x400,0x2000,0x4000,0x8000]
def s40_C16:=toC16 s40_t.cuts
def s40_K16:=toC16 (s40_t.kws.map mkKwM)
theorem s40_cfg:DagCfg true s40_R s40_T s40_E s40_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s40_PM s40_QM s40_C16 s40_K16:=mkDagCfg s40_B s40_tp (by decide+kernel)
def s40_code (_:Nat):Nat×Nat:=(65536,65536)
def s40s:=Packed.states g_in4 g_bank 11
def s40h:=Packed.hints s40_code
def s40_d_4:=s40s 1 [15]
set_option maxHeartbeats 0 in
theorem s40_l_4:LevelN true s40_T 4 s40_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s40h 0 1 [0]) s40_cfg (LevelN_nil true s40_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 5 := lowSearch s40_B s40_l_4 (by decide +kernel)

def s41_T:Nat:=0xaaacaaacaaacaaac
def s41_R:List Nat:=[0,1,2,3]
def s41_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s41_B:baseOK s41_T s41_R s41_E=true:=by decide+kernel
theorem s41_s_0:SliceProp true s41_R s41_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false):=mkSlice (w:=0) s41_B s7_B s7_L (by decide+kernel)
def s41_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
theorem s41_Z_ok:∀ s ∈ s41_Z,SliceProp true s41_R s41_T s:=by
 intro s hs;simp only [s41_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s41_s_0
def s41_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s41_t:Tabs:=(s41_C.map (mkCut true s41_Z),[],[[]],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
theorem s41_tp:TabsP true s41_R s41_T s41_t:=mkTabsP (cutsGood s41_Z_ok (by decide+kernel)) (by decide+kernel)
def s41_PM:List Nat:=[4,8,32,0x80,0x200,0x800,0x2000,0x8000]
def s41_QM:List Nat:=[1,2,16,64,0x100,0x400,0x1000,0x4000]
def s41_C16:=toC16 s41_t.cuts
def s41_K16:=toC16 (s41_t.kws.map mkKwM)
theorem s41_cfg:DagCfg true s41_R s41_T s41_E s41_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s41_PM s41_QM s41_C16 s41_K16:=mkDagCfg s41_B s41_tp (by decide+kernel)
def s41_code (_:Nat):Nat×Nat:=(65536,65536)
def s41s:=Packed.states g_in4 g_bank 11
def s41h:=Packed.hints s41_code
def s41_d_3:=s41s 1 [15]
set_option maxHeartbeats 0 in
theorem s41_l_3:LevelN true s41_T 3 s41_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s41h 0 1 [0]) s41_cfg (LevelN_nil true s41_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 4 := lowSearch s41_B s41_l_3 (by decide +kernel)

def s42_T:Nat:=0x88f088f088f088f0
def s42_R:List Nat:=[0,1,2,3]
def s42_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s42_B:baseOK s42_T s42_R s42_E=true:=by decide+kernel
theorem s42_s_0:SliceProp true s42_R s42_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s42_B s7_B s7_L (by decide+kernel)
def s42_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s42_Z_ok:∀ s ∈ s42_Z,SliceProp true s42_R s42_T s:=by
 intro s hs;simp only [s42_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s42_s_0
def s42_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s42_t:Tabs:=(s42_C.map (mkCut true s42_Z),[],[[]],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
theorem s42_tp:TabsP true s42_R s42_T s42_t:=mkTabsP (cutsGood s42_Z_ok (by decide+kernel)) (by decide+kernel)
def s42_PM:List Nat:=[16,32,64,0x80,0x800,0x8000]
def s42_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s42_C16:=toC16 s42_t.cuts
def s42_K16:=toC16 (s42_t.kws.map mkKwM)
theorem s42_cfg:DagCfg true s42_R s42_T s42_E s42_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s42_PM s42_QM s42_C16 s42_K16:=mkDagCfg s42_B s42_tp (by decide+kernel)
def s42_code (_:Nat):Nat×Nat:=(65536,65536)
def s42s:=Packed.states g_in4 g_bank 11
def s42h:=Packed.hints s42_code
def s42_d_3:=s42s 1 [15]
set_option maxHeartbeats 0 in
theorem s42_l_3:LevelN true s42_T 3 s42_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s42h 0 1 [0]) s42_cfg (LevelN_nil true s42_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 4 := lowSearch s42_B s42_l_3 (by decide +kernel)

def s43_T:Nat:=0x88a088a088a088a0
def s43_R:List Nat:=[0,1,2,3]
def s43_E:List (Nat×Nat×Nat):=[(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem s43_B:baseOK s43_T s43_R s43_E=true:=by decide+kernel
def s43_Z:List SliceD:=[]
theorem s43_Z_ok:∀ s ∈ s43_Z,SliceProp true s43_R s43_T s:=fun _ h=>by cases h
def s43_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s43_t:Tabs:=(s43_C.map (mkCut true s43_Z),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
theorem s43_tp:TabsP true s43_R s43_T s43_t:=mkTabsP (cutsGood s43_Z_ok (by decide)) (by decide+kernel)
def s43_PM:List Nat:=[32,0x80,0x800,0x8000]
def s43_QM:List Nat:=[1,2,4,8,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s43_C16:=toC16 s43_t.cuts
def s43_K16:=toC16 (s43_t.kws.map mkKwM)
theorem s43_cfg:DagCfg true s43_R s43_T s43_E s43_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s43_PM s43_QM s43_C16 s43_K16:=mkDagCfg s43_B s43_tp (by decide+kernel)
def s43_code (_:Nat):Nat×Nat:=(65536,65536)
def s43s:=Packed.states g_in4 g_bank 11
def s43h:=Packed.hints s43_code
def s43_d_3:=s43s 1 [15]
set_option maxHeartbeats 0 in
theorem s43_l_3:LevelN true s43_T 3 s43_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s43h 0 0 [0]) s43_cfg (LevelN_nil true s43_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 4 := lowSearch s43_B s43_l_3 (by decide +kernel)

def stop_T:Nat:=0xfac83208372a372a
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,3,7),(3,0,8),(4,38,54),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem stop_s_0:SliceProp true stop_R stop_T (0x4400440044004400,4,[2,5,4],true):=mkSlice (w:=10) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1:SliceProp true stop_R stop_T (0xc0c0000,3,[0,3],false):=mkSlice (w:=18) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2:SliceProp true stop_R stop_T (0x4400000044000000,3,[2,5],true):=mkSlice (w:=26) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3:SliceProp true stop_R stop_T (0xc0000000c000000,3,[0,5],true):=mkSlice (w:=26) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4:SliceProp true stop_R stop_T (0xa0a00000000,3,[1,3],false):=mkSlice (w:=33) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5:SliceProp true stop_R stop_T (0xc0c0c0c,3,[0,3],false):=mkSlice (w:=2) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6:SliceProp true stop_R stop_T (0xa0000000a00000,3,[1,5],true):=mkSlice (w:=21) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7:SliceProp true stop_R stop_T (0xa0a0a0a00000000,4,[4,1,3],false):=mkSlice (w:=33) stop_B s25_B s25_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8:SliceProp true stop_R stop_T (0xcc00cc00000000,3,[4,0,2],false):=mkSlice (w:=34) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9:SliceProp true stop_R stop_T (0xa000a000a000a0,4,[1,5,4],true):=mkSlice (w:=5) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10:SliceProp true stop_R stop_T (0x303000003030000,4,[0,3,5],false):=mkSlice (w:=16) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a,6,[1,3,5,4],true):=mkSlice (w:=1) stop_B s21_B s21_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12:SliceProp true stop_R stop_T (0xffff00000000,6,[0,3,2,1],false):=mkSlice (w:=32) stop_B s27_B s27_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13:SliceProp true stop_R stop_T (0xc000c000c000c00,4,[0,5,4],true):=mkSlice (w:=10) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14:SliceProp true stop_R stop_T (0xaaaaaaaa00000000,5,[4,3,2,1],false):=mkSlice (w:=33) stop_B s38_B s38_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15:SliceProp true stop_R stop_T (0x5555000055550000,6,[2,5,3,1],false):=mkSlice (w:=16) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16:SliceProp true stop_R stop_T (0xf0000000f00000,4,[1,5,0],false):=mkSlice (w:=20) stop_B s18_B s18_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17:SliceProp true stop_R stop_T (0xaaaa00000000,4,[3,2,1],false):=mkSlice (w:=33) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18:SliceProp true stop_R stop_T (0xff000000ff0000,6,[1,5,0,2],false):=mkSlice (w:=16) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19:SliceProp true stop_R stop_T (0x5500550055005500,5,[1,5,4,2],true):=mkSlice (w:=8) stop_B s23_B s23_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20:SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c,6,[4,0,5,3],false):=mkSlice (w:=2) stop_B s22_B s22_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21:SliceProp true stop_R stop_T (0xaa00aa00aa00aa,5,[2,5,4,1],true):=mkSlice (w:=1) stop_B s23_B s23_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22:SliceProp true stop_R stop_T (0x3333000033330000,5,[3,0,2,5],false):=mkSlice (w:=16) stop_B s17_B s17_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23:SliceProp true stop_R stop_T (0xa0a00000a0a0000,5,[1,3,5],true):=mkSlice (w:=17) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24:SliceProp true stop_R stop_T (0xcccc0000,4,[0,3,2],false):=mkSlice (w:=18) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25:SliceProp true stop_R stop_T (0x30300000303,4,[0,3,5],false):=mkSlice (w:=0) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26:SliceProp true stop_R stop_T (0x5500000055000000,4,[1,5,2],true):=mkSlice (w:=24) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27:SliceProp true stop_R stop_T (0x4444000044440000,4,[2,5,3],false):=mkSlice (w:=18) stop_B s18_B s18_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28:SliceProp true stop_R stop_T (0xffff0000,5,[0,3,2,1],false):=mkSlice (w:=16) stop_B s16_B s16_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29:SliceProp true stop_R stop_T (0xf000f000f000f0,5,[4,1,5,0],false):=mkSlice (w:=4) stop_B s31_B s31_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30:SliceProp true stop_R stop_T (0xaa000000aa0000,4,[2,5,1],true):=mkSlice (w:=17) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a0,5,[1,3,5,4],true):=mkSlice (w:=5) stop_B s40_B s40_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32:SliceProp true stop_R stop_T (0xc0c00000c0c,4,[0,5,3],false):=mkSlice (w:=2) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33:SliceProp true stop_R stop_T (0xcccccccc,4,[0,3,2],false):=mkSlice (w:=2) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34:SliceProp true stop_R stop_T (0xcc000000cc000000,4,[0,2,5],true):=mkSlice (w:=26) stop_B s11_B s11_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35:SliceProp true stop_R stop_T (0xf000f000f000f00,5,[1,5,4,0],true):=mkSlice (w:=8) stop_B s23_B s23_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36:SliceProp true stop_R stop_T (0xa0a0a0a000000000,3,[4,3,1],false):=mkSlice (w:=37) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37:SliceProp true stop_R stop_T (0xcc00cc00cc00cc00,5,[0,2,5,4],true):=mkSlice (w:=10) stop_B s33_B s33_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38:SliceProp true stop_R stop_T (0xf0f00000000,4,[0,1,3],false):=mkSlice (w:=32) stop_B s24_B s24_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39:SliceProp true stop_R stop_T (0xc0c,3,[0,3],false):=mkSlice (w:=2) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40:SliceProp true stop_R stop_T (0x333300003333,5,[3,0,2,5],false):=mkSlice (w:=0) stop_B s17_B s17_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41:SliceProp true stop_R stop_T (0xf0f0f0f00000000,5,[0,4,1,3],false):=mkSlice (w:=32) stop_B s39_B s39_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42:SliceProp true stop_R stop_T (0xaaaa0000aaaa0000,6,[2,1,3,5],true):=mkSlice (w:=17) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43:SliceProp true stop_R stop_T (0xf0f0f0f,4,[0,3,1],false):=mkSlice (w:=0) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44:SliceProp true stop_R stop_T (0x5050505000000000,3,[4,3,1],false):=mkSlice (w:=36) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45:SliceProp true stop_R stop_T (0xf0f00000f0f00000,5,[5,3,0,1],false):=mkSlice (w:=20) stop_B s15_B s15_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46:SliceProp true stop_R stop_T (0xcccccccccccccccc,8,[4,5,0,2,3],false):=mkSlice (w:=2) stop_B s35_B s35_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47:SliceProp true stop_R stop_T (0xff000000ff000000,5,[1,0,2,5],true):=mkSlice (w:=24) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48:SliceProp true stop_R stop_T (0xf0f00000f0f,7,[0,5,3,1],false):=mkSlice (w:=0) stop_B s20_B s20_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49:SliceProp true stop_R stop_T (0x550000005500,3,[1,5,2],true):=mkSlice (w:=8) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50:SliceProp true stop_R stop_T (0xaa000000aa,3,[2,5,1],true):=mkSlice (w:=1) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51:SliceProp true stop_R stop_T (0xa0a00000a0a,4,[1,3,5],true):=mkSlice (w:=1) stop_B s18_B s18_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,6,[4,5,3,0,1],false):=mkSlice (w:=4) stop_B s37_B s37_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53:SliceProp true stop_R stop_T (0xaaaa0000aaaa,5,[1,2,5,3],true):=mkSlice (w:=1) stop_B s28_B s28_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54:SliceProp true stop_R stop_T (0x5555555500000000,4,[2,4,3,1],false):=mkSlice (w:=32) stop_B s43_B s43_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55:SliceProp true stop_R stop_T (0xf0000000f00,3,[1,5,0],true):=mkSlice (w:=8) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_56:SliceProp true stop_R stop_T (0xf0f,4,[0,3,1],false):=mkSlice (w:=0) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_57:SliceProp true stop_R stop_T (0xffff,5,[0,3,2,1],false):=mkSlice (w:=0) stop_B s16_B s16_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_58:SliceProp true stop_R stop_T (0xff000000ff00,4,[1,5,0,2],true):=mkSlice (w:=8) stop_B s41_B s41_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_59:SliceProp true stop_R stop_T (0xcccc,4,[0,3,2],false):=mkSlice (w:=2) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_60:SliceProp true stop_R stop_T (0xcccc0000cccc0000,6,[5,0,2,3],false):=mkSlice (w:=18) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_61:SliceProp true stop_R stop_T (0xffff0000ffff,9,[0,5,3,2,1],false):=mkSlice (w:=0) stop_B s30_B s30_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_62:SliceProp true stop_R stop_T (0xa0a00000a0a00000,4,[1,3,5],true):=mkSlice (w:=21) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_63:SliceProp true stop_R stop_T (0x5555555555555555,7,[4,2,5,3,1],false):=mkSlice (w:=0) stop_B s36_B s36_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_64:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,9,[4,0,5,3,1],false):=mkSlice (w:=0) stop_B s26_B s26_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_65:SliceProp true stop_R stop_T (0x5050505050505050,4,[4,5,3,1],false):=mkSlice (w:=4) stop_B s42_B s42_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_66:SliceProp true stop_R stop_T (0xcc000000cc0000,3,[5,0,2],false):=mkSlice (w:=18) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_67:SliceProp true stop_R stop_T (0xff000000ff,4,[0,1,5,2],false):=mkSlice (w:=0) stop_B s29_B s29_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_68:SliceProp true stop_R stop_T (0xf0f00000f0f0000,7,[0,5,3,1],false):=mkSlice (w:=16) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_69:SliceProp true stop_R stop_T (0xffff0000ffff0000,10,[5,0,2,3,1],false):=mkSlice (w:=16) stop_B s19_B s19_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_70:SliceProp true stop_R stop_T (0x5050000050500000,3,[5,3,1],false):=mkSlice (w:=20) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_71:SliceProp true stop_R stop_T (0xff00ff00ff00ff,7,[4,1,5,0,2],false):=mkSlice (w:=0) stop_B s36_B s36_L (by decide+kernel)
def stop_Z:List SliceD:=[(0x4400440044004400,4,[2,5,4],true),(0xc0c0000,3,[0,3],false),(0x4400000044000000,3,[2,5],true),(0xc0000000c000000,3,[0,5],true),(0xa0a00000000,3,[1,3],false),(0xc0c0c0c,3,[0,3],false),(0xa0000000a00000,3,[1,5],true),(0xa0a0a0a00000000,4,[4,1,3],false),(0xcc00cc00000000,3,[4,0,2],false),(0xa000a000a000a0,4,[1,5,4],true),(0x303000003030000,4,[0,3,5],false),(0xa0a0a0a0a0a0a0a,6,[1,3,5,4],true),(0xffff00000000,6,[0,3,2,1],false),(0xc000c000c000c00,4,[0,5,4],true),(0xaaaaaaaa00000000,5,[4,3,2,1],false),(0x5555000055550000,6,[2,5,3,1],false),(0xf0000000f00000,4,[1,5,0],false),(0xaaaa00000000,4,[3,2,1],false),(0xff000000ff0000,6,[1,5,0,2],false),(0x5500550055005500,5,[1,5,4,2],true),(0xc0c0c0c0c0c0c0c,6,[4,0,5,3],false),(0xaa00aa00aa00aa,5,[2,5,4,1],true),(0x3333000033330000,5,[3,0,2,5],false),(0xa0a00000a0a0000,5,[1,3,5],true),(0xcccc0000,4,[0,3,2],false),(0x30300000303,4,[0,3,5],false),(0x5500000055000000,4,[1,5,2],true),(0x4444000044440000,4,[2,5,3],false),(0xffff0000,5,[0,3,2,1],false),(0xf000f000f000f0,5,[4,1,5,0],false),(0xaa000000aa0000,4,[2,5,1],true),(0xa0a0a0a0a0a0a0a0,5,[1,3,5,4],true),(0xc0c00000c0c,4,[0,5,3],false),(0xcccccccc,4,[0,3,2],false),(0xcc000000cc000000,4,[0,2,5],true),(0xf000f000f000f00,5,[1,5,4,0],true),(0xa0a0a0a000000000,3,[4,3,1],false),(0xcc00cc00cc00cc00,5,[0,2,5,4],true),(0xf0f00000000,4,[0,1,3],false),(0xc0c,3,[0,3],false),(0x333300003333,5,[3,0,2,5],false),(0xf0f0f0f00000000,5,[0,4,1,3],false),(0xaaaa0000aaaa0000,6,[2,1,3,5],true),(0xf0f0f0f,4,[0,3,1],false),(0x5050505000000000,3,[4,3,1],false),(0xf0f00000f0f00000,5,[5,3,0,1],false),(0xcccccccccccccccc,8,[4,5,0,2,3],false),(0xff000000ff000000,5,[1,0,2,5],true),(0xf0f00000f0f,7,[0,5,3,1],false),(0x550000005500,3,[1,5,2],true),(0xaa000000aa,3,[2,5,1],true),(0xa0a00000a0a,4,[1,3,5],true),(0xf0f0f0f0f0f0f0f0,6,[4,5,3,0,1],false),(0xaaaa0000aaaa,5,[1,2,5,3],true),(0x5555555500000000,4,[2,4,3,1],false),(0xf0000000f00,3,[1,5,0],true),(0xf0f,4,[0,3,1],false),(0xffff,5,[0,3,2,1],false),(0xff000000ff00,4,[1,5,0,2],true),(0xcccc,4,[0,3,2],false),(0xcccc0000cccc0000,6,[5,0,2,3],false),(0xffff0000ffff,9,[0,5,3,2,1],false),(0xa0a00000a0a00000,4,[1,3,5],true),(0x5555555555555555,7,[4,2,5,3,1],false),(0xf0f0f0f0f0f0f0f,9,[4,0,5,3,1],false),(0x5050505050505050,4,[4,5,3,1],false),(0xcc000000cc0000,3,[5,0,2],false),(0xff000000ff,4,[0,1,5,2],false),(0xf0f00000f0f0000,7,[0,5,3,1],false),(0xffff0000ffff0000,10,[5,0,2,3,1],false),(0x5050000050500000,3,[5,3,1],false),(0xff00ff00ff00ff,7,[4,1,5,0,2],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
 · exact stop_s_67
 · exact stop_s_68
 · exact stop_s_69
 · exact stop_s_70
 · exact stop_s_71
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(46,[(0,0,1)]),(52,[]),(53,[]),(54,[]),(48,[(0,0,2)]),(55,[]),(46,[(3,1,4)]),(56,[]),(46,[(1,1,2)]),(57,[]),(48,[(2,0,2)]),(58,[]),(18,[(0,0,1)]),(59,[]),(12,[(3,1,3)]),(60,[]),(61,[(0,0,2),(1,5,3)]),(62,[]),(63,[(0,1,4)]),(64,[(2,1,2)]),(64,[(0,1,4)]),(48,[(0,0,3)]),(64,[(0,2,4)]),(64,[(3,3,4)]),(64,[(0,1,3)]),(64,[(2,2,3)]),(65,[]),(64,[(0,2,3)]),(64,[]),(66,[]),(64,[(3,2,3)]),(64,[(3,2,4)]),(64,[(2,1,3)]),(64,[(0,1,2)]),(64,[(0,3,4)]),(18,[(2,0,1)]),(64,[(1,2,3)]),(11,[(1,0,1)]),(42,[(0,1,3)]),(11,[(2,0,1)]),(48,[(2,0,3)]),(46,[(0,0,1),(3,1,4)]),(46,[(0,0,1),(1,1,2)]),(64,[(0,2,4),(3,5,1)]),(67,[]),(64,[(0,1,4),(1,5,3)]),(64,[(0,2,4),(0,1,3)]),(68,[]),(64,[(3,3,4),(3,5,1)]),(69,[(0,1,3),(1,5,2),(0,4,0)]),(42,[(3,1,3)]),(61,[(0,1,4)]),(69,[(1,1,2),(0,5,4)]),(64,[(2,1,4)]),(61,[(0,1,4),(1,5,2)]),(64,[(2,2,3),(3,5,1)]),(69,[(0,1,3),(1,5,2),(2,4,0)]),(69,[(0,0,4),(1,5,3)]),(69,[(0,1,3),(0,4,0),(1,5,6)]),(64,[(0,2,4),(3,5,3)]),(69,[(1,2,3),(0,5,0)]),(61,[(3,2,4)]),(61,[(1,0,2)]),(61,[(2,0,2)]),(61,[(2,1,2)]),(61,[(0,0,2)]),(61,[(0,1,2)]),(69,[(1,1,3),(0,4,0),(3,6,5)]),(15,[(0,0,3)]),(69,[(0,1,3),(1,5,2),(0,4,6)]),(61,[(0,0,4)]),(61,[(0,0,2),(3,5,1)]),(61,[(0,1,4),(3,5,2)]),(69,[(0,0,4),(3,5,3)]),(69,[(0,0,4),(3,5,1)]),(61,[(0,0,1)]),(64,[(0,1,3),(0,5,4)]),(61,[]),(69,[(1,1,0),(2,4,3),(3,6,5)]),(69,[(0,0,4),(1,5,1)]),(61,[(0,2,4)]),(69,[(3,3,4),(3,5,0)]),(61,[(3,0,2)]),(69,[(1,0,2),(0,5,4)]),(61,[(3,0,1)]),(69,[(1,1,2),(0,4,5),(3,6,0)]),(64,[(3,3,4),(3,5,2)]),(69,[]),(61,[(3,0,4)]),(69,[(1,2,3),(2,5,0)]),(69,[(3,1,0),(2,4,3),(1,6,5)]),(69,[(0,1,4),(2,3,0),(1,6,5)]),(64,[(3,3,4),(1,5,2)]),(69,[(1,1,2),(0,0,4)]),(69,[(2,0,3)]),(61,[(0,0,2),(1,5,3),(0,4,6)]),(69,[(1,0,3)]),(69,[(0,1,4),(0,3,0),(1,5,6)]),(69,[(3,0,4),(2,1,3)]),(69,[(0,1,3),(1,5,2),(0,4,6),(0,7,0)]),(61,[(0,1,4),(3,5,0)]),(69,[(0,1,3),(1,5,2),(0,6,0)]),(69,[(3,0,4)]),(69,[(1,0,1),(0,5,4)]),(69,[(1,0,3),(0,5,4)]),(69,[(1,2,3),(0,5,4)]),(64,[(0,1,3),(0,5,2)]),(61,[(0,0,2),(1,5,3),(0,4,1)]),(69,[(0,1,3),(1,5,2)]),(69,[(0,1,3),(0,0,4)]),(70,[]),(69,[(3,3,4),(1,5,0)]),(61,[(2,0,2),(0,1,4)]),(68,[(3,1,2)]),(61,[(0,0,2),(1,5,3),(0,6,1)]),(61,[(0,0,2),(1,5,3),(1,0,2)]),(64,[(0,1,4),(3,5,2)]),(69,[(0,0,4)]),(69,[(0,0,4),(2,1,3)]),(61,[(3,2,4),(3,5,1)]),(61,[(3,0,1),(3,5,2)]),(69,[(0,1,3),(1,5,2),(2,6,0)]),(69,[(0,0,4),(3,1,3)]),(61,[(0,0,2),(3,5,0),(1,5,3)]),(69,[(1,1,2),(0,5,0)]),(69,[(2,0,3),(0,5,4)]),(69,[(3,0,3),(3,5,4)]),(61,[(2,4,2),(3,5,0),(1,6,3)]),(64,[(2,2,3),(0,1,4)]),(69,[(1,2,3),(3,5,4)]),(69,[(3,3,4),(1,1,2)]),(69,[(3,2,3),(0,0,4)]),(61,[(1,2,4)]),(69,[(0,4,0),(1,2,3),(3,5,6)]),(61,[(0,0,4),(1,5,2)]),(69,[(3,0,1),(3,5,4)]),(69,[(2,1,2),(0,0,4)]),(69,[(1,0,1),(3,3,4)]),(69,[(1,0,4),(2,5,2)]),(69,[(1,3,4),(2,5,2)]),(69,[(1,1,2),(0,4,5),(1,6,3)]),(69,[(1,2,3),(0,0,4)]),(69,[(1,1,3),(0,0,4)]),(61,[(0,0,2),(1,5,3),(3,5,1)]),(15,[(0,0,1)]),(69,[(2,4,2),(2,5,3),(3,6,0)]),(69,[(3,0,4),(0,0,4)]),(69,[(0,0,4),(1,5,2)]),(69,[(2,0,4)]),(64,[(0,4,2),(0,1,3),(1,5,6)]),(42,[(2,1,3)]),(61,[(0,0,2),(1,5,3),(1,5,1)]),(69,[(1,1,2),(0,4,0),(3,6,5)]),(69,[(0,1,4),(3,5,0)]),(69,[(2,1,4),(1,5,2)]),(61,[(2,2,4)]),(69,[(0,1,4),(1,0,2)]),(69,[(1,1,2),(2,5,4)]),(69,[(0,1,4),(3,0,3)]),(69,[(0,1,3),(3,0,4)]),(69,[(3,3,4)]),(69,[(1,2,3),(3,0,4)]),(64,[(0,4,1),(3,3,2),(3,6,1)]),(61,[(0,0,4),(3,5,1)]),(69,[(1,2,4),(0,5,0)]),(69,[(3,2,3),(3,0,4)]),(69,[(3,0,4),(1,5,3)]),(64,[(2,1,2),(3,5,3)]),(69,[(1,0,1),(2,5,3)]),(69,[(3,0,1),(1,5,3)]),(69,[(1,1,2),(2,1,0),(2,4,2)]),(61,[(3,0,4),(1,5,2)]),(69,[(0,1,3),(1,5,2),(0,4,6),(3,7,0)]),(64,[(2,1,2),(3,3,4)]),(69,[(3,0,3)]),(69,[(2,0,2),(2,5,3)]),(69,[(3,0,1)]),(69,[(0,0,3),(3,5,4)]),(69,[(1,1,3),(0,5,4)]),(69,[(0,1,4),(0,0,3)]),(64,[(0,1,3),(0,4,2),(2,5,6)]),(69,[(2,0,4),(1,1,2)]),(69,[(3,2,4),(3,0,1)]),(61,[(1,0,2),(0,5,1)]),(64,[(0,1,3),(3,5,2)]),(69,[(1,0,4)]),(69,[(1,3,4),(0,5,0)]),(69,[(2,0,1),(1,5,3)]),(69,[(0,1,4)]),(69,[(2,3,4),(3,5,0)]),(69,[(0,0,1)]),(69,[(3,3,4),(2,0,1)]),(69,[(0,3,4)]),(69,[(1,1,3),(0,5,0)]),(69,[(1,0,2)]),(69,[(2,1,3)]),(69,[(1,1,2),(0,4,5),(3,4,0)]),(69,[(0,0,3)]),(69,[(2,1,3),(0,4,0),(3,6,3)]),(69,[(2,1,4),(3,5,0)]),(69,[(1,0,1)]),(64,[(1,2,3),(0,5,4)]),(69,[(3,2,3),(3,0,1)]),(69,[(3,0,1),(1,5,2)]),(69,[(1,0,3),(2,5,2)]),(69,[(1,1,2),(0,4,5),(3,3,0)]),(69,[(3,2,4)]),(69,[(2,0,2),(0,1,4)]),(69,[(1,2,3)]),(64,[(2,1,2),(0,2,3)]),(69,[(2,0,2)]),(69,[(1,3,4),(1,2,3)]),(61,[(2,0,4)]),(61,[(2,0,2),(0,0,2)]),(69,[(3,3,4),(1,0,2)]),(69,[(2,0,1),(3,5,4)]),(69,[(1,3,4)]),(69,[(1,1,2),(2,5,3)]),(69,[(1,1,2),(1,4,3),(0,5,6)]),(69,[(1,3,4),(1,0,1)]),(69,[(1,1,0),(1,4,3),(0,6,5)]),(69,[(1,1,4),(0,5,0)]),(69,[(1,1,2),(2,5,0)]),(69,[(1,1,2),(0,4,5),(1,4,3)]),(61,[(0,0,2),(1,5,3),(0,4,6),(3,7,1)]),(69,[(3,1,4)]),(69,[(3,3,4),(2,0,2)]),(69,[(1,1,3)]),(61,[(0,0,2),(1,5,1)]),(69,[(3,2,3),(0,1,4)]),(69,[(1,1,2),(3,0,1)]),(69,[(3,2,3),(0,0,1)]),(69,[(0,1,3),(3,5,0)]),(69,[(2,0,3),(1,1,2)]),(69,[(0,1,3)]),(61,[(0,0,4),(3,5,2)]),(69,[(2,1,4),(3,0,3)]),(69,[(1,0,2),(2,5,3)]),(69,[(2,0,1)]),(61,[(2,1,4)]),(69,[(3,1,4),(3,5,0)]),(69,[(0,0,1),(3,5,4)]),(69,[(2,1,3),(3,5,4)]),(69,[(0,1,3),(3,5,4)]),(69,[(0,0,1),(1,5,3)]),(69,[(3,1,3),(3,5,4)]),(69,[(1,1,2),(2,4,3),(3,6,5)]),(61,[(3,2,4),(3,5,0)]),(64,[(0,1,3),(3,5,4)]),(64,[(0,1,4),(3,5,3)]),(69,[(2,1,4)]),(69,[(0,3,4),(3,5,0)]),(69,[(2,3,4)]),(69,[(2,1,3),(3,5,0)]),(69,[(2,0,3),(3,5,4)]),(69,[(3,1,3),(3,5,0)]),(69,[(0,0,1),(1,5,2)]),(69,[(1,1,2)]),(69,[(2,0,2),(3,5,4)]),(69,[(1,2,3),(1,5,0),(0,4,6)]),(69,[(3,1,4),(1,5,3)]),(69,[(3,0,3),(1,5,2)]),(69,[(1,3,4),(1,1,2)]),(69,[(3,0,4),(1,5,2)]),(69,[(2,1,2)]),(69,[(0,1,4),(1,5,3)]),(61,[(0,0,2),(0,1,4)]),(61,[(1,2,4),(2,5,3)]),(61,[(3,0,4),(3,5,2)]),(69,[(1,2,4)]),(69,[(3,2,3),(3,5,4)]),(69,[(3,2,3),(3,5,0)]),(69,[(3,2,3)]),(69,[(1,1,2),(3,3,0),(3,6,5)]),(69,[(1,1,2),(0,4,5),(1,3,0)]),(69,[(1,1,2),(0,4,5),(1,6,0)]),(48,[(0,0,2),(3,4,1)]),(69,[(3,0,4),(1,1,2)]),(69,[(1,0,3),(3,5,4)]),(61,[(0,0,2),(0,4,1),(1,5,6)]),(61,[(0,2,4),(3,5,0)]),(61,[(0,1,2),(3,5,0)]),(61,[(2,1,2),(3,5,0)]),(69,[(3,1,3)]),(69,[(1,1,2),(1,0,3)]),(61,[(2,0,4),(1,5,3)]),(61,[(1,0,2),(0,5,4)]),(69,[(2,0,2),(0,5,4)]),(69,[(0,0,4),(1,0,3)]),(69,[(3,0,1),(0,0,4)]),(61,[(0,0,2),(1,5,3),(3,6,4)]),(69,[(1,0,1),(0,0,4)]),(69,[(2,3,4),(1,2,3)]),(69,[(1,1,2),(3,4,0),(3,6,5)]),(69,[(1,0,2),(3,5,4)]),(69,[(1,1,2),(1,2,3)]),(69,[(3,3,4),(1,5,2)]),(61,[(0,0,2),(1,5,3),(3,4,6)]),(69,[(0,0,3),(1,5,2)]),(69,[(2,1,4),(1,1,2),(0,4,6)]),(69,[(2,0,2),(1,5,3)]),(69,[(0,1,4),(1,5,2)]),(69,[(1,1,4)]),(69,[(0,3,4),(1,5,2)]),(69,[(0,0,4),(3,0,3)]),(69,[(2,0,3),(1,5,2)]),(69,[(3,2,4),(3,5,0)]),(69,[(2,1,3),(1,5,2)]),(69,[(2,1,4),(2,3,0),(1,6,5)]),(69,[(1,1,2),(0,4,5),(3,3,0),(1,7,6)]),(61,[(3,0,1),(1,5,2)]),(61,[(1,0,4)]),(69,[(0,3,0),(1,3,0),(3,5,6)]),(69,[(0,1,4),(1,5,0)]),(69,[(3,0,4),(2,1,2)]),(69,[(3,0,4),(1,1,3)]),(61,[(0,0,2),(1,5,4),(1,5,3)]),(61,[(1,2,4),(0,5,0)]),(69,[(3,0,4),(3,3,4)]),(61,[(1,2,4),(0,2,4)]),(69,[(3,0,4),(3,1,3)]),(69,[(2,0,3),(1,0,3)]),(69,[(0,1,3),(1,5,2),(0,4,6),(0,4,0)]),(69,[(1,1,4),(2,5,3)]),(61,[(0,0,2),(1,0,2),(3,5,6)]),(61,[(2,1,4),(1,5,2)]),(69,[(0,1,3),(1,5,2),(0,4,6),(2,7,0)]),(69,[(2,0,4),(1,5,2)]),(69,[(2,0,4),(1,5,3)]),(69,[(1,0,2),(1,5,3)]),(69,[(2,1,4),(1,5,3)]),(69,[(2,3,4),(1,5,2)]),(69,[(2,4,2),(2,5,3),(1,6,0)]),(61,[(0,0,2),(1,5,4)]),(69,[(1,2,4),(2,5,3)]),(61,[(0,0,2),(1,0,2)]),(61,[(2,0,4),(1,5,2)]),(69,[(2,1,3),(1,1,2)]),(69,[(3,2,4),(1,1,2)]),(69,[(0,1,3),(1,5,0)]),(69,[(1,0,4),(2,5,3)]),(69,[(0,1,3),(1,5,2),(0,4,6),(0,6,0)]),(61,[(0,0,2),(1,5,3),(3,4,1)]),(61,[(2,0,2),(3,0,2)]),(69,[(3,0,1),(2,0,2)]),(69,[(0,4,0),(1,3,0),(3,5,6)]),(69,[(3,2,4),(1,5,3)]),(64,[(2,1,2),(0,3,4)]),(61,[(0,0,2),(1,5,3),(3,6,1)]),(69,[(1,2,3),(2,5,0),(0,4,6)]),(69,[(3,0,1),(0,0,3)]),(69,[(1,1,3),(2,5,0)]),(64,[(0,2,3),(3,5,1)]),(69,[(2,0,2),(1,0,3)]),(69,[(2,1,3),(1,5,0)]),(69,[(2,0,1),(1,0,3)]),(69,[(1,1,2),(0,4,5),(1,4,0)]),(69,[(1,1,2),(1,3,0),(0,5,6)]),(69,[(3,2,3),(1,5,0)]),(69,[(2,0,3),(1,0,1)]),(69,[(3,1,3),(1,5,0)]),(61,[(2,1,4),(3,5,0)]),(69,[(0,3,4),(1,5,0)]),(69,[(3,1,4),(1,5,0)]),(69,[(3,0,3),(0,0,1)]),(69,[(3,0,3),(2,0,3)]),(69,[(1,2,3),(2,5,0),(3,6,4)]),(69,[(0,1,3),(1,5,2),(0,4,6),(1,7,0)]),(61,[(2,2,4),(3,5,0)]),(71,[(0,1,4)]),(69,[(3,2,4),(3,2,3)]),(69,[(3,2,3),(1,3,4)]),(69,[(3,2,4),(2,0,2)]),(69,[(0,4,0),(1,4,0),(3,5,6)]),(61,[(0,0,2),(3,5,4),(1,5,3)]),(61,[(0,4,2),(1,4,2),(3,5,6)]),(69,[(0,1,3),(1,5,2),(2,4,0),(3,7,6)]),(61,[(0,0,2),(3,5,4)]),(69,[(2,1,4),(1,1,2)]),(64,[(0,2,3),(0,1,4)]),(64,[(2,1,2),(2,4,3),(1,5,6)]),(61,[(2,1,4),(2,0,2)]),(61,[(0,0,2),(1,5,4),(1,5,1)]),(64,[(0,1,4),(0,3,2),(1,5,6)]),(61,[(2,1,4),(0,0,2)]),(61,[(1,0,4),(0,5,2)]),(69,[(2,1,3),(0,4,0),(3,6,4)]),(61,[(2,0,4),(3,5,2)]),(69,[(0,1,3),(1,5,2),(2,6,0),(3,7,4)]),(61,[(1,0,4),(2,5,2)]),(69,[(1,1,2),(0,4,5),(1,3,0),(3,6,7)]),(69,[(1,1,0),(3,4,0),(3,6,5)]),(63,[(0,1,4),(3,5,3)]),(64,[(0,4,1),(3,3,2),(1,6,5)]),(61,[(0,0,2),(3,5,4),(3,5,1)]),(61,[(3,2,4),(2,2,4)]),(61,[(0,0,2),(3,5,4),(1,5,1)]),(69,[(0,1,3),(1,5,2),(0,6,0),(2,4,7)]),(69,[(1,1,3),(0,4,0),(2,5,0)]),(69,[(0,1,3),(1,5,0),(0,4,0)]),(61,[(0,0,2),(3,4,1),(1,6,5)]),(69,[(0,4,0),(3,5,4),(1,5,3)]),(69,[(0,1,3),(1,5,2),(0,6,0),(3,7,6)]),(61,[(0,0,2),(1,5,3),(1,4,6)]),(18,[(0,0,3)]),(69,[(1,0,1),(3,0,4)]),(64,[(0,1,3),(0,4,2),(3,6,3)]),(69,[(1,1,2),(1,2,3),(2,6,0)]),(69,[(0,1,3),(1,5,2),(0,4,0),(3,7,6)]),(69,[(3,0,3),(3,0,4)]),(69,[(0,1,3),(0,4,0),(3,6,4)]),(69,[(1,1,2),(2,4,3),(2,5,0)]),(69,[(0,1,4),(3,2,0),(1,6,5)]),(69,[(2,1,0),(0,3,0),(2,4,6)]),(69,[(2,0,2),(1,0,2)]),(61,[(1,0,2),(2,5,3)]),(69,[(1,1,2),(0,4,5),(1,6,3),(1,6,0)]),(69,[(3,0,1),(2,0,1)]),(69,[(1,1,0),(3,3,0),(3,6,5)]),(69,[(0,1,0),(2,3,0),(1,6,5)]),(69,[(1,0,4),(0,0,4)]),(69,[(0,1,0),(1,1,0),(3,5,6)]),(69,[(0,0,1),(1,0,1)]),(69,[(0,0,3),(1,0,3)]),(69,[(2,4,3),(3,2,0),(1,5,6)]),(64,[(0,1,4),(3,5,3),(3,5,2)]),(61,[(0,0,4),(2,2,4)]),(64,[(0,4,2),(3,5,3),(3,6,1)]),(69,[(1,1,2),(0,4,5),(1,6,3),(2,7,0)]),(69,[(0,1,3),(0,4,0),(1,5,6),(3,6,4)]),(61,[(2,0,4),(0,2,4)]),(71,[(0,1,4),(3,5,3)]),(69,[(1,1,3),(0,4,0),(3,6,4)]),(69,[(1,1,0),(2,4,3),(3,6,5),(2,4,0)]),(64,[(0,4,2),(2,1,5),(3,6,3)]),(69,[(1,1,0),(2,4,3),(2,4,0)]),(69,[(3,1,3),(0,4,0),(3,6,4)]),(69,[(0,1,3),(1,5,2),(0,4,0),(3,7,4)]),(64,[(2,1,2),(3,5,3),(2,4,3)])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[],[[]],[1,3,5,8,9,10,12,13,17,19,21,24,25,26,28,29,35,41,44,45,51,54,55,57,59,60,61,62,63],[0,2,4,6,7,11,14,15,16,18,20,22,23,27,30,31,32,33,34,36,37,38,39,40,42,43,46,47,48,49,50,52,53,56,58])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[2,8,32,0x100,0x200,0x400,0x1000,0x2000,0x20000,0x80000,0x200000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x800000000,0x20000000000,0x100000000000,0x200000000000,0x8000000000000,0x40000000000000,0x80000000000000,0x200000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_QM:List Nat:=[1,4,16,64,0x80,0x800,0x4000,0x8000,0x10000,0x40000,0x100000,0x400000,0x800000,0x8000000,0x40000000,0x80000000,0x100000000,0x200000000,0x400000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x40000000000,0x80000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x10000000000000,0x20000000000000,0x100000000000000,0x400000000000000]
def stop_C16:=toC16 stop_t.cuts
def stop_K16:=toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 491 491 0x7ffffffff 29 35 0x800000000 (ofL [0x800000001,0x200000000400,0x80000000100000,0x40000000,0x10000000020,0x4000000008000,0x2000000,0x800000001,0x200000000400,0x80000000100000,0x40000000,0x10000000020,0x4000000008000,0x2000000,0x800000001,0x200000000400,0x100000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffffffff]) stop_PM stop_QM stop_C16 stop_K16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (65540,12) else (65538,12)) else (65539,11)) else (99,10)) else (bif bt v 9 then (96,10) else (78,10))) else (bif bt v 8 then (bif bt v 9 then (77,10) else (76,10)) else (bif bt v 9 then (75,10) else (74,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (73,10) else (72,10)) else (bif bt v 9 then (71,10) else (69,10))) else (bif bt v 8 then (bif bt v 9 then (66,10) else (64,10)) else (bif bt v 9 then (63,10) else (37,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (70,9) else (67,9)) else (bif bt v 8 then (65,9) else (62,9))) else (bif bt v 7 then (bif bt v 8 then (61,9) else (60,9)) else (bif bt v 8 then (59,9) else (58,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (35,9) else (34,9)) else (bif bt v 8 then (33,9) else (5,9))) else (bif bt v 7 then (68,8) else (56,8))) else (bif bt v 6 then (bif bt v 7 then (55,8) else (54,8)) else (bif bt v 7 then (53,8) else (52,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (51,8) else (49,8)) else (bif bt v 7 then (46,8) else (45,8))) else (bif bt v 6 then (bif bt v 7 then (41,8) else (38,8)) else (bif bt v 7 then (32,8) else (28,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (27,8) else (26,8)) else (bif bt v 7 then (24,8) else (19,8))) else (bif bt v 6 then (50,7) else (48,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (44,7) else (42,7)) else (bif bt v 6 then (39,7) else (36,7))) else (bif bt v 5 then (bif bt v 6 then (31,7) else (30,7)) else (bif bt v 6 then (29,7) else (25,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (23,7) else (13,7)) else (bif bt v 6 then (3,7) else (2,7))) else (bif bt v 5 then (bif bt v 6 then (1,7) else (0,7)) else (40,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (22,6) else (21,6)) else (bif bt v 5 then (20,6) else (17,6))) else (bif bt v 4 then (bif bt v 5 then (16,6) else (10,6)) else (bif bt v 5 then (9,6) else (7,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (6,6) else (4,6)) else (65544,5)) else (bif bt v 4 then (18,5) else (15,5))))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (14,5) else (12,5)) else (bif bt v 4 then (11,5) else (8,5))) else (bif bt v 3 then (65543,4) else (65542,4))) else (bif bt v 2 then (bif bt v 3 then (65541,4) else (65537,4)) else (65536,3))))
def stops:=Packed.states g_in6 g_bank 11
def stoph:=Packed.hints stop_code
def stop_d_4:=stops 6 [0xc219324a9a41021ce1,0xc2c8e0d59c2c820559,0x5cce0ff992c8207a9]
set_option maxHeartbeats 0 in
theorem stop_l_4:LevelN true stop_T 4 stop_d_4:=levelStep_fast (nl:=0) (nx:=[]) (stoph 0 491 [0]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide+kernel)
def stop_x_4:=toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4:6=stop_d_4.length:=rfl
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 491 491 6 0x7ffffffff 0x800000000 (ofL [0x800000001,0x200000000400,0x80000000100000,0x40000000,0x10000000020,0x4000000008000,0x2000000,0x800000001,0x200000000400,0x80000000100000,0x40000000,0x10000000020,0x4000000008000,0x2000000,0x800000001,0x200000000400,0x100000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nl:=6) (nx:=stop_x_4) hs stop_cfg stop_l_4 stop_n_4 rfl h
def stopd5_0:=stops 40 [0x1ba0d912404f8f94ea,0x3644a00051ba0c9205,0x59541eee831d808804,0x20439560025432c126,0xd2081b22421030a3a4,0x81aa212029040c90,0xd1250855840c10e748,0x95a00c7c8f0d6821cc,0x21ce50cf425695b843,0xd30ca0018c7ccda450,0x8739410a1759885027,0x874904943103b29100,0x2182660851d9481100,0xa400845cea40126085,0xe0418c8530400880ce,0x48827c713a0c6427a0,0xe93a1472821ad14760,0xf8cba424a56ba1dd29,0xd421cad006464782a8,0x393020874844]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 11 491 [0x92f2f736ffd15fbf7e,0x6d7]) (by decide+kernel)
def stopd5_1:=stops 40 [0xb10872b53020cf921,0x563849431d2189ccad,0x1e212610e569028819,0x908ea40821d21a5d8e,0xcb49d0439cb481067c,0xcb4bd0439cae830ee9,0xb3d831f39b21bd0ee9,0x334106a8f909ec72a1,0x334026686334019186,0xc40a20674861df087,0x818ee9d34840c21ce9,0x5133d0c1af0872b430,0x72b4026886a884800d,0x2421821421cec20708,0x31c16398e31c082c45,0x64a16228cd04162f8e,0xa24a1f25699293991e,0x9255827a32ac6c4515,0xd29560845cc9cea049,0x9a718a73e90872ac13,0]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 10 492 [0x55dc315371c547154]) (by decide+kernel)
def stopd5_2:=stops 40 [0x812e410a1336028ec,0xf5207504201567500,0x921565684119207504,0x50c93a420648559d21,0xd427cad08f4e55840f,0xa13e748409f0ab3a43,0x707a91f382ac8f081e,0x88fb415647ce11923e,0x5599600226a9962336,0x8c99738207a9973820,0x6d19612d0559973820,0x4491e10466d196103d,0xa6b8de2322ee5684b8,0xb95611ea4b36811247,0x1ab29d90414728d585,0xdf186aca76411253b2,0xf4ea0819647a7526c8,0x97410411e9f011eac8,0x423d3aa811e]
set_option maxHeartbeats 0 in
theorem stopl5_2:stopL5 stopd5_2:=stopg5 (stoph 2 491 [0xfffd]) (by decide+kernel)
def stopd5_3:=stops 40 [0x58204ba1411eb4ba,0xd45820559d470facba,0xd458207a9d41061f59,0x20b384ba1458208c9,0xc2acea641059ce2600,0x2065853886a441059,0x710d3c82080a710d4c,0x75000814e21a91500a,0x1025c4350a083fe21a,0x4ba06104342acea00,0x8c5e420559c6005e42,0x812e14e81841ff0a73,0xe15671bd7843878800,0xfa12102a47fccb0814,0xaba0707fccb0820e0f,0xe96410e065a42f6210,0xb936f6a70ab7b30870,0x7274844dd4db3c823d,0xb32c2a46acab081525,0xb0812e15665904840a,0x1025c224cb0812e28c,0x6940e1b29820559d2]
set_option maxHeartbeats 0 in
theorem stopl5_3:stopL5 stopd5_3:=stopg5 (stoph 9 491 [0xcfbfbebef7ffbab77]) (by decide+kernel)
def stopd5_4:=stops 40 [0x2120ab3a4034087109,0x4f87121641211c484,0xc8e06c9e2ca81c3c59,0x41015674806410e242,0xc581b2848838356748,0xab2ac22c0ab3a401,0x1b215655d03857274d,0xa83d4e15610464e1d2,0x8f7615675047b90ab3,0xa855956104642ace90,0x2ace37bd081567187,0x2ee7487a8f0956f7e1,0x10ab4c103d4e908232,0xd491d2d020449969ae,0xbb32c215dbe09c6103,0xe78842bb0fb32c2502,0x51c235665255b20847,0x37ce364106ace36410,0x224e36410cace36411,0xa20e909186ace36410,0x81e]
set_option maxHeartbeats 0 in
theorem stopl5_4:stopL5 stopd5_4:=stopg5 (stoph 16 493 [0x10722aabecc1838389,0x1859cc70b]) (by decide+kernel)
def stopd5_5:=stops 26 [0x32d08f0cb32d0820cb,0xd411364ab081eab0e9,0x42b920b3a8cb423e19,0x40464ab087da572748,0xe51190d92ac23e2957,0xcd2752028e52752c28,0xa4eaf8e28e55435a28,0xa0b99c3649d5f2451c,0x4e12474b408b32f32d,0xe670f11731870e908b,0xb3a422ce0ff9d22f22,0xb1733812e6c8b99c0c,0xada0d98a33422d384a,0x4e31252]
set_option maxHeartbeats 0 in
theorem stopl5_5:stopL5 stopd5_5:=stopg5 (stoph 8 496 [0x1554310c6575]) (by decide+kernel)
def stop_d_5:=((stopd5_0 ++ (stopd5_1 ++ stopd5_2)) ++ (stopd5_3 ++ (stopd5_4 ++ stopd5_5)))
theorem stop_l_5:stopL5 stop_d_5:=(LevelN_append (LevelN_append stopl5_0 (LevelN_append stopl5_1 stopl5_2)) (LevelN_append stopl5_3 (LevelN_append stopl5_4 stopl5_5)))
def stop_x_5:=toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5:226=stop_d_5.length:=by decide+kernel
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 491 491 226 0x7ffffffff 0x800000000 (ofL [0x800000001,0x200000000400,0x80000000100000,0x40000000,0x10000000020,0x4000000008000,0x2000000,0x800000001,0x200000000400,0x80000000100000,0x40000000,0x10000000020,0x4000000008000,0x2000000,0x800000001,0x200000000400,0x100000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nl:=226) (nx:=stop_x_5) hs stop_cfg stop_l_5 stop_n_5 rfl h
def stopd6_0:=stops 40 [0x31683be58de226f8ab,0x7331d83167385680d8,0x15a006d4cf01b062ce,0x662bdf347f01b1d1ce,0xbf63e29c06c0db39f6,0x7e0cf11b7c53804e52,0x36fc19e15af88f0031,0x8ff1988f00ebc19e00,0xbe796fe1f11e0139c,0xa14828ee1c7145786,0x411ef8ea1c086dcea,0xfa637be88de106dcab,0xf546f7c7ca579f28de,0xab01c031d3c03643a5,0xf07c5580e180e9e198,0x61969d23780e019a74,0x1c0ccccb01c2]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 16 491 [0x19c97fba7bb99f678b,0x2f1ae75caa]) (by decide+kernel)
def stopd6_1:=stops 40 [0x78274956fafc0ccccb,0xc0051863b428c3643b,0x28c106c896051e62b,0x28c1064b028dd063d,0x598ee0014609d24c0,0xd0f17db23df646f0a3,0x7020d9242d01ee18a,0x440218f8741b2484b,0x3dc1063b003a0d212c,0x81a415e9f01a4663b0,0x3e0afc3483f0310697,0x3a813a2013c834c348,0x3a80022013a815e201,0xd1dc0a43e3a83dc702,0x4cb1bc3de611e1ee09,0x14ad0f70cd2b5f746f,0xe20ef8a77df1bc3dc4,0xec70bb17b7c53bf08d,0x40d90eb]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 69 492 [0xc7c865954e7ef7aefd,0x9cd3fd8be0cf2a189e,0x864abb5162aed76a56,0xe557c19ec5fb41c57d,0xb4f7afddb5dbd669be,0xbf433d8473d863b867,0x15935e2b99]) (by decide+kernel)
def stopd6_2:=stops 40 [0x31d212a17610474bb,0x40c75841018f9083,0xf9081b21d3482063c4,0xc74840d50f90818474,0x1051d6002563a40040,0x19a13315608224ab04,0x3cc7c7fb5988f001ad,0x872bc3ac317a00a543,0xdc3643b43141476940,0xb70c7695bbf1863b4a,0x18a24b483642892802,0x18c7cbd7e50c5e80a4,0x62810e76800c52a21a,0x80023d310a12528578,0x71604f8ea003814c42,0xe5810a1754a810a986,0x51da4021caf0150819,0x2906c841250c40]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 102 497 [0x9c7b33af34f753aaff,0xb4753dc712ff67f7cf,0xe3d958e326ebed7ba4,0x9b8e2471cf7cd3dedc,0xdb3dfbbbaa5eb88b8a,0x9e8738188ad23fbd7d,0xae33c9979726cbe331,0xe32f9e9e46062068f8,0xc70fee8cfbb2d8a8e2,0xac33dfdd15c30d]) (by decide+kernel)
def stopd6_3:=stops 40 [0x1aa104340520c4125,0xc24a40af0c4021ced0,0x60df207e000550821,0x83101496022010e77,0x83104d29020d9082c8,0x8238029020c4164a5d,0xc000835420a6760d50,0xe0df2077020c4021d2,0x441f1d40841014965,0x12520770220285d52a,0x9821877023cfce7502,0x112149600133047709,0x84604e100d897c80,0xe9d67d2000126090e4,0x604a900258290c044e,0xe3a900e04292a40001,0x9097a00634119c8013,0x41064c01063213f031,0x43178122e831e83824,0x412443824415e489fa,0x20f0c68dc003824]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 40 513 [0x39ef1c3860e22b40c4,0xf747fe8186a06224b4,0x34315b3df1c4cb20cd,0xd47714dba99d77f9]) (by decide+kernel)
def stopd6_4:=stops 40 [0x9020c691c0b10c68fc,0x3e431a3f01061ad3f3,0xcd431f838119a864e0,0x6348e527418d268e8,0xad3b81067eb3f09041,0x1a4b00021ad3b815e1,0x23485027c68ea04485,0x33c7499b822ac00938,0x860649693ac8738624,0xda9da3f80a4e8e7a4e,0x8774afa598afa40851,0x41b22c226a1b21da0,0x3e72ec2c43643b4726,0x3815442c160a87c82,0xd19e01d5433cc8c7f0,0x26a18eda9988f0153,0x586b04395a58218ad0,0xb13390c76801c98106,0x7de18bd0016218ed0]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 53 523 [0x5ab3638ee1886fbfdf,0x2c274d3d724dcde26c,0xaad556efd1c0fdfd97,0x67c806601893a42c5a,0x265d39a062a9e6a7b1,63]) (by decide+kernel)
def stopd6_5:=stops 40 [0xced0c7e25ef20dd0dd,0xc276a60d98ed4c0821,0xdd0dd0c4f25e820c1,0xcba0df8fc0c7e65eb4,0x2f593a0c7a8e0c1be7,0x82d4fc2c30c5e8d886,0x7618bd0937418f5741,0x4cf4317a1277831da6,0x523810439d7db0063e,0x2bc1067c758e041852,0x872bdd061476ba087,0x7892862b437a1476fa,0x819779040caba440a5,0xe90a2b46061033a6a0,0xa53b481429caf1dd1b,0x55cf57ed0c5e860a70,0x3a424c30539ea1829c,0x1fbc315a1b262]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 58 530 [0xa837f708540428103,0x808315b7d872ea861,0xfefdc05c0a9f254216,0x4f89e6a12f5099e6ac,0xc2160b8a9124ff4d40,0xaa8b085c2ae085c2aa,0xaab5ca5cd345e9f]) (by decide+kernel)
def stopd6_6:=stops 40 [0xba1261b21dafe218ad,0x45f433c31ba2fbc831,0x88e97f50c56bf9862f,0x18384ad4c10e56800d,0xb081c6063b44a4315a,0xb460ac863b46060853,0xe8cac0872b40049863,0xea408364587b06a828,0xd93d24b49d06c8928,0xd4bb064c69023878d2,0x3fb9ea007520419611,0x1925a458ae8324b483,0x8ed014837a49405274,0x43753b4317a58a1621,0x63b69020873b490437,0xba1ba0830ee9db4836,0x6a2987eee831ea7ea1,0x119f86a8a48004182d,0x418f5002fe1aa21a00,0xf9cf91afbc18ed1af7,0x418]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 63 536 [0xc30fdf45fb2f2c30fd,0x425558a186a5bb66ea,0x5860b4955566e9095a,0x97449ba724f6a89490,0xb3dbc1c3c5c3844483,0xf697da0c30b2b0dfde,0x100661e5]) (by decide+kernel)
def stopd6_7:=stops 40 [0x23bb06a88c823950f9,0x991862f400e041aa29,0xd53d21a01d06a886,0x4354cc66867f9a86e8,0x1c083043a53d831c3e,0xccd4cd0c5e820cf8e9,0xced741821ced001877,0x8edbc18214ec0de821,0x29da19fecbdbc2b21,0xce9a41b2081a534831,0xf22fa48218dd0d9040,0x4b1430819d21aa0819,0x20c20694920861033e,0x20872b40061033a405,0xd0c3ba56d20c3ba76d,0x1028539da2fa9de18d,0xc14e7a860a74f13d43,0xe1b21daffa18ad1af0,0x20429d840e1b21da35,0x2d6a21a2b21b21da1b,24]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 83 545 [0xcc0312ac85860e0b4,0x562bec580cc0d0d690,0xc26afbfb58538aee16,0xdd26b1c31033fc7358,0x6f9e861ab8a73d224a,0x2c30c57554d4561dbb,0xa9c95947f45a0b47fe,0x8d96187e860b378e2,0x2ddb3756387b]) (by decide+kernel)
def stopd6_8:=stops 40 [0x5e1aa21a35e193cced,0x133cfc0035e18ed003,0xeb510d4d10d50f90d5,0xfe18eda810e56800c9,0x439da0081c31da40ef,0xb3f0afc34009f8a030,0xc0c7f22567e0ac8612,0x1fc8429f82b218214f,0x8ac863f00060853b03,0x218ed1598050c76c01,0x428ed0c8821ced002b,0x20891da26b98af1350,0xf0ad98e9ac4b31da58,0x35ad98ed2c11350476,0x23049ee5582acf8e91,0xc163d0f31c082c4ce5,0x21490801c082c5231,0x27c718e4c0b3246393,0xc10588a3b71662ad30,0xc4cf0b1cc57822732b,0x64a002]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 64 553 [0xc343073cad239ba474,0xeddb37d0cf4dd35972,0x3846384189fedbb69e,0xafbf8e11c237bd54de,0x7e638788b0f1225d36,0x733846c8b0e1061d27,0x13ef0e]) (by decide+kernel)
def stopd6_9:=stops 40 [0x3785893995e16228ad,0x13995e9b30439da4e6,0x416808de0f32792fb3,0x107c8a3b42549e4be3,0x8ad0f9385c87ce62bc,0x69988f680b319e1f22,0x5e24a48ad0424a48ed,0x91bc9664f93b734039,0x3621865f02d4f8e380,0xe7c86f8a2b53eff17c,0x6568ebc1be7582c01b,0x3f4af640851da1bf01,0xecaf3a39c6c6115ec9,0x4af1b180d2bef0d895,0x4205252cb315e006c,0x1082453ac47a14768e,0xe0843e3ac7161823cc,0xb0ef15]
set_option maxHeartbeats 0 in
theorem stopl6_9:stopL6 stopd6_9:=stopg6 (stoph 52 532 [0x784640232081811884,0xb16632a6ea846615f2,0x58b8eafd37542330a8,0x27fe84680c4e9fa654,0xa7fec42340ed3f08d0,0x3567f756393f754ca]) (by decide+kernel)
def stopd6_10:=stops 40 [0x45fe03cafbce82d4ee,0x57849de74738bf8a2b,0x98af0930428edbc676,0x6abe3a8cf6f15e127,0x821172ac1077be3a81,0x31c09d0a48c160cc75,0xe2ac17a7c718274f8e,0xe4ff3a87021253ac23,0xe1173ac13e3273a813,0x27c11275822032ac13,0x15e3bf988f05022558,0x13cc57892fa2bc495d,0x875032bd40421caf8,0x62ae05f315f02b98ab,0xa30809cf032379f4e,0xbc40808a3b534c415f,0x619c687036579a1882,0x1e384c0ee602a]
set_option maxHeartbeats 0 in
theorem stopl6_10:stopL6 stopd6_10:=stopg6 (stoph 67 536 [0x7dbb9b770c3132434d,0xafbfbe7ed524411a85,0xffba0208d81673eeef,0x71ef1ddc23706c3fb2,0x7f72f08e011255dc23,0xec5535012aad577f77,0x6fee11c8f47342391,0x33efbafbe8474023a]) (by decide+kernel)
def stopd6_11:=stops 40 [0xc080a4b2146604126,0x3024292c00266c0ee1,0x31ac0ce40b180a4310,0x9207d0438196412a00,0xc209c04097207d040a,0x38412aa07081f41041,0x412a09406104a8004,0x449d41080a3a827c1,0x9c2f4324e0659da108,0xc91476800c93876923,0x324224af0858e57840,0x39c3e420649c0cb4a4,0x49c4a680649c3e4212,0x51d213e1239d600206,0x893ac216395610324,0x8e47ce0c91466840c9,0x3d95e192289eced9c5,0x4fa7584384fa7c9639,0x112578409f147684f8,0x9f210e06584fa5213e,0x140e04f]
set_option maxHeartbeats 0 in
theorem stopl6_11:stopL6 stopd6_11:=stopg6 (stoph 63 571 [0x2d1dc37fbbac7570c4,0x77e777563864bfd5cb,0x35f7cbba0e19031df5,0x9bfba4750fdc33dc31,0x67742f1c2f32063bb3,0xafa9ec63ddddcc]) (by decide+kernel)
def stopd6_12:=stops 40 [0x9f147480087027d29,0x3e28cd0813e1127584,0x3e28edb413e28cd9c1,0x5493ee027c51da68a1,0x9c00e19f3841c37670,0x8dd9c11247ce0828cf,0xd0a33c01cb46788396,0x1409733ed04491e12,0xaf28156578759c2f4,0x40a936c464a15e1ea5,0x8208388c844d52ee70,0x9d40e1b610924e1f33,0xc1280c42e70008710b,0x7c2493ae704f8210b9,0x3820449973820a32c2,0x41072d232102a6d1b7,0x10e5a42e81cb46d8,0x9f045a42c25019690b,0x4b41126584b428cb0]
set_option maxHeartbeats 0 in
theorem stopl6_12:stopL6 stopd6_12:=stopg6 (stoph 81 581 [0x23bab719c38640caf4,0xfa18dafd48388196ff,0xde2ab5d0bafb62291f,0xf0eea7c1c4c540931e,0x58f477bfc30b153d68,0xc59cdfdeff771c4bfc,0x8cee6f97741c32063b,0xe1332063ff7746741e,0x7285520]) (by decide+kernel)
def stopd6_13:=stops 40 [0xeb387c80085025d0b,0xf81d67584281567584,0x144f67584345147584,0x1192875840f5287584,0xf843c28eb0831e5584,0xea00204b99e12e1f64,0x4495e102acaf6410e1,0x5e7162a3e791c2f4e0,0x28ed1770892bd41421,0x10384af4c11257a608,0x57842428ed00d0219e,0x5b9e610aecaf24112,0x16495e12105b9d6c82,0x7641151e6c824239fe,0x639c0320873b209f0e,0x6acaf082051da1214,0x57fc1912bc404495e2,0x6455176322a0e]
set_option maxHeartbeats 0 in
theorem stopl6_13:stopL6 stopd6_13:=stopg6 (stoph 78 572 [0x1228090422a813ce85,0xda6737e6128009342a,0x12700918048411dcc,0x3d425201278550251,0x1e1298d7dcdfa184a6,0xe9bd37095001263d17,0xfa12b0f7dcdc2551ef,0x182570c9ef412b037e,0x1abec425a012c80960,0xc8f425c012d809647a,0x25c012d009607bfa12,0x6a12d8f4]) (by decide+kernel)
def stopd6_14:=stops 40 [0x68008b1521600644af,0x1475ac0892bc22c147,0x4411257aa0892ac22a,0x8285d4eb083ca28eb,0xb2bc208c95e103d4af,0xb2bd424224af0890a,0xe8432c464224af0895,0xe11e9f40024c32c004,0x21c0cb4a8211e97410,0x204b9f45820549f458,0x50387d160820e27058,0x4a0312a005821c4a8b,0xf889222c13e084a8b0,0xb044491043eb2e8b04,0x9310a0058274221400,0x449d45820a3a80160,0x7032d2a08e051d6582,0x9f41059c2a4fa082ce,0x1059c61c4a820b384b,0x82ce20e270]
set_option maxHeartbeats 0 in
theorem stopl6_14:stopL6 stopd6_14:=stopg6 (stoph 98 605 [0xcd5f4dd3d16dd57337,0xcf7dfdf7d7554dd927,0x737f7d024c7bafbf79,0x65494db25fab41ebdf,0x25a7bba1f74753354a,0xa7b960a9ee78ad0f13,0xd9b306161be4dcbafb,0x37ee858641cf7e5964,0x7e9efce3e7c7f72ff9,0x4179d59]) (by decide+kernel)
def stopd6_15:=stops 40 [0x167387d0416738b138,0x10d4c8004167389550,0x5040a710d3c821c0a7,0x9621a75043819621a9,0x869f4102a4434fa081,0x541041c10d4e0204b8,0xa070434fa09f0e086a,0xe086a5470434364fa,0x4f3179087032d23001,0x45e4204b9e62f2102a,0x9f0e2462f21041c4c,0x364f3179a070f3179,0xd23002f210e2462f27,0x32c29ce3087032c29,0x70a73cc20548539e61,0x74c420c3814e918409,0x87029d62621041c0a,0x87029d23a07029cf3,0x521967584383fe7580,0x65a521032c25ceb081,0x4843819649294c10e0,0xe065ac4a4208381969,0x586c9d740e0659d610,0xe06]
set_option maxHeartbeats 0 in
theorem stopl6_15:stopL6 stopd6_15:=stopg6 (stoph 107 620 [0xfd132a3a582a47e7df,0xa3b85de5151dcbf3c2,0x7291f59e78af3cd335,0xbfb9b5f71ccf4772ce,0xa7bc7999f42ebce5a7,0xe8a9ac7bff58c8e382,0x51ab109eaad2ff8dfe,0x6e5864bfe315ab385e,0x5a69352cf7449e4632,0x9cdd5481a90b0dcdf5,0x372e290f3]) (by decide+kernel)
def stopd6_16:=stops 40 [0x5484b9b6412102a4db,0x9b67d0481d0a93e820,0x9e703e102a4f308152,0x840a98213ac2054a6e,0x84f815275841815275,0x24208388c800815275,0x21c42c82681c36c8,0x1ce1f2412002196412,0x973fd36cfece17610d,0x9736c2083812e8c840,0x9d60021c09742e81c0,0x6c20c0973ac241184b,0xac204bbc36c2080973,0x6c25009736c27c0973,0x800812e75840970fb3,0xe5350387c800812e65,0x7c804c10e253c821c3,0x925340e123e5a0438,0xe1d61040c389480087,0x71311870364eba030,0xc821c3c59041]
set_option maxHeartbeats 0 in
theorem stopl6_16:stopL6 stopd6_16:=stopg6 (stoph 79 641 [0xc77ddd0bba475b6919,0x855ff5890bbfbc6ff0,0xcd255ffce2efce2eeb,0x9b334b48c9b3c5173c,0x891323647152e3498c,0xca8dfffd72a45c6bb0,0x2225ca9a6a025c3ff5,0x1911c49ba463cda651,0x4a7f25a224347746e8]) (by decide+kernel)
def stopd6_17:=stops 40 [0x82211c4a4208391931,0x4041c3e427c1071290,0x820e25220e06c9f3,0xa07161f213e1c58948,0x438b12938b0364f9,0x469340e1f543e1c3ac,0x740b2ce1d740e1059f,0xeb0070364eb0140e1d,0x51d6102acab08702ac,0x94ab0870224eb0870,0xe1041b67fe1061d612,0x9c21574060f09d67f,0x27c34b3ac20f08a3ae,0xe081774a425034b36c,0x1770893ad414215613,0x4f209f0eb00a1a5584,0x2ad3040893ad304147,0x27c3af7000865840e1,0x6810cb681281b6d0]
set_option maxHeartbeats 0 in
theorem stopl6_17:stopL6 stopd6_17:=stopg6 (stoph 118 658 [0x864c1555c376c4324b,0x3fcccfdbe3458386e7,0xda0b166cdf58e27b4,0xe4b893ee98861c54dd,0x28f489284549092524,0x4e89549a8d9052a0d2,0x26232b2f3b0a1172c6,0xbe01260c918997b601,0x5732ddebcc16a5fecd,0xcdfdd009306c0930a5,0x8049849e944a31bc59,0x3457f990c9339bfbea,0xcee689df99b2f3742f,0x8ee648]) (by decide+kernel)
def stopd6_18:=stops 40 [0x5842411275842428e9,0xceb0940d34eb085765,0x53ac241495610d343e,0x75840a50d93ac2500a,0x8d242501895043fb18,0x284159d61280c20b4a,0x92c61d21062879d61,0x820549e610611f9d61,0x210549d6102a631e6c,0x821949e610411f9f21,0x3e1649d61211949d6c,0x904f82123641211c61,0xf3641281e6c827c38d,0xc71806410e36410364,0x28e909f044648c2428,0x2925c8410356758410,0x10426f9d642220b908,0x1041959d61042009d6,0xe8847e1561040449d6,0x82d2112]
set_option maxHeartbeats 0 in
theorem stopl6_18:stopL6 stopd6_18:=stopg6 (stoph 109 652 [0xbc2a506c30c15304af,0x3cd415480aa0054e2,0x5e6a642a90f35530aa,0xcf3bbd3f7f765e6a6,0x966e6d40971cf4c2a8,0x118bc51bde37fbb677,0x2ab067777b055402aa,0x27e15680ab03b812e0,0xdd02af0ee910ab83ba,0xc005581dd2ee285541,0x4afd6ff0ac41aff0a,0xb1d818156031534159,0x31b36640ac4055a02a,0x5987d2b50ab8056619,0x6007350abc32fa56a1,0x1937a85]) (by decide+kernel)
def stopd6_19:=stops 40 [0x55802112ac8460bcab,0x34ea08802f0eb00a22,0x9d61064541ceb00109,0xd92ee80c897613e0c8,0xcaceb0010644eb1910,0x3650b0847eb0f908b0,0x893ac22c14748008b0,0x906255996842ac22c0,0x2102a4fa09f0d1ceb0,0x49059f50661281f469,0x5275842cb20b3a8205,0xd610b2cfb4eb085961,0xb2e6804495612815c9,0x1094051d706a3dd024,0x125c1b9d24261092cf,0x45133a400424b3a42,0x847e758423f8393ac0,0x211255840d91475800,0x9fc51d61110449d61b,0x10510a9d610]
set_option maxHeartbeats 0 in
theorem stopl6_19:stopL6 stopd6_19:=stopg6 (stoph 101 692 [0xa37f7317e90a56a6d9,0xc74ea51ffed98569d4,0x48dd0c87c994050954,0x3a9e2657f285ffb368,0xb97e177943ee6e3fbb,0xdda93495a85dfdcda3,0x31b10e17a323747d2b,0x5e6cf4a37af4464888,0x9a597a423731b31bf6,0x8ed57bbff37366333a,0xd4dea6d11932637464,0x77]) (by decide+kernel)
def stopd6_20:=stops 40 [0x83b0828eb08282aceb,0x81ea28eb082a0f4eb,0xc20448559d6103d4ab,0x112a1675845090893a,0x8c95610464224eb08,0x431465c1f840893ac2,0x44f667ce3451467ce1,0xce3c28cf9c31e47ce1,0x91f3930a336700c465,0x1214668051523e7070,0x467ce7c47c208827e7,0x667ce142ea67ce1e51,0x4648f00a2e47da144f,0xc7b4f88fb448519a01,0x3382fc514e002fcb34,0x7000bf98670009d0bf,0x2fcb34ce0017e59a7,0x5f8a2b8005fa8d99c0,0x80628ad2cf14578]
set_option maxHeartbeats 0 in
theorem stopl6_20:stopL6 stopd6_20:=stopg6 (stoph 59 670 [0x8300930a0d21947a2f,0x2a3015084cafc04d8,0x9301815a80ac8054c,0x48a1cd4bd41af66cdc,0x4c0e5f26a4a8e01261,0x57802ba015105ce702,0x5cce77bfccee7652b8,0x27b3e77f79934d65dd,3]) (by decide+kernel)
def stopd6_21:=stops 40 [0xb1456c218fe80a28ad,0xa8e9a795f08d3caf0e,0x29f25a308ab2d18457,0x1472c251f2bcb44442,0x98a2b40169aa33d914,0x1f09228af847145796,0x33b40085cc33863e61,0x6580e416676f224f0b,0x6611e9854c33406298,0x850f3a4bc8b0a3b438,0xd44cf005822cea4c5,0x2cd051da00d448f00d,0x27490a334b28242925,0xc42e48524a4854c334,0x2bd01e611e253308f2,0xa611e13af88f407353,0x768a3b479454451d6f,0xd146a66796a8a2bcb0,9]
set_option maxHeartbeats 0 in
theorem stopl6_21:stopL6 stopd6_21:=stopg6 (stoph 27 601 [0xeeb855813d8f773772,0x2998da982bd06a71cd,0x9e6b446d3d93057a]) (by decide+kernel)
def stopd6_22:=stops 40 [0x5211530cf146a730cf,0x142eb30cf1e51530cf,0xa3b6134515f09628af,0x2ea75884be2ac42440,0x4051da0148c8f10914,0x29724a1724051da5ae,0xa1e74979101476a620,0x51da01495a19e9880,0x4e5790b92202925684,0x49039d90820292584a,0xc40524ac880a394429,0x263103d63101473888,0xb480a3b42ec80a3b45,0x9408a2b431480a3b43,0x511e302f8ab4091456,0x28314569aa8a23c43c,0x8ed1331456a06828cd,0x92b613c2e4ad0dd242,0x21446f1290b]
set_option maxHeartbeats 0 in
theorem stopl6_22:stopL6 stopd6_22:=stopg6 (stoph 17 512 [0x57c0c15f0f74f74f4f,0x23b01020364617a7e8,0x6e4]) (by decide+kernel)
def stopd6_23:=stops 40 [0x4004986e99e432c8b7,0xb0cf8531fd00498a33,0x572aca14d5cab00432,0x2be1546f21b1456803,0x80caf2d91457a0117,0x578c68a23c029591e8,0x2c515b0ae28af21914,0x871be2ac38c90a3b50,0x912428e50012215e63,0xe26e4851ca122f8a70,0x34669ac8a2b44ddf14,0x5435a67f285923f90a,0x51214690d1ad145680,0xc121486800af0b5339,0x24dc0a334029691fb9,0x2e5680c188e985b1bc,0x13e2ac7263029214c2,0x726117397]
set_option maxHeartbeats 0 in
theorem stopl6_23:stopL6 stopd6_23:=stopg6 (stoph 27 517 [0xe993d437aafb17193d,0xafc35341050655f63,0x57d0afc057e0c1058]) (by decide+kernel)
def stopd6_24:=stops 40 [0x5a67c22e72a6c0f8e5,0x8cb85dc455a9780c46,0x56222a6388cb111018,0x28cd1050e12b4cdf11,0x14228ede50be47b6e4,0x96d8a2b4284384af4c,0x51db0c628ad8611456,0xa8a2949d4515a994cc,0x11665b40f3146693,0x170ca5db408b387cee,0xb17336da045a069d61,0xc247c806811665b408,0x65e758459214748b99,0x8b0972eccbc6f08b24,0x22e670bb08b1870e90,0x59c0cb3a45e422ce1e,0xe670b908b3812e7c84,0x22eb1d20022ce1d22,0x458a2ac22c5cc61d60,0]
set_option maxHeartbeats 0 in
theorem stopl6_24:stopL6 stopd6_24:=stopg6 (stoph 70 701 [0x5820c16004bff33b8b,0xd6efac585840c6cca8,0x206cc1618166161610,0x2c306d53058815542c,0x6e1628545aa6e0baf4,0xaacb0b180b54dc2c50,0x648166e16400b1c73e,0x8370b204b0b187bd61,0x16287737166f516164,0xb282a]) (by decide+kernel)
def stopd6_25:=stops 40 [0x40341b333c22ccbcab,0xdc36648521bb9a0a33,0xdc00724cd1b32428ed,0x90ddcf88fdc25248cd,0x68f49214768f4b4242,0x7894b4246680683926,0x1466806814267b47c4,0x2921476a07922b5b34,0x92147687392147687,0xa92147486992147685,0x1f0ce37a9b921476a9,0xa46f64a725ba088409,0xaa7708af28786b2de1,0xe51cc851ca20a2451d,0x4f8a76448a53b23028,0x410e8a3b4b74a1cb76,0x3c20d58c73922c62bc,0x8a72458c538e2458c7,0x8cf]
set_option maxHeartbeats 0 in
theorem stopl6_25:stopL6 stopd6_25:=stopg6 (stoph 21 715 [0xfa2cc67fe186437c8b,0x8f1cc2d554de9ff5e]) (by decide+kernel)
def stopd6_26:=stops 40 [0x102e228ed101aa28ed,0xe2ac56df15e5be28ad,0xbc2f4ab7d0da5785eb,0x14216a670053d23e1,0x510a9da0024c394cf0,0xdb0e237ac1172b424c,0xa2b504c515ab1f08b9,0xee28ad8751456c398,0xc568e5be2b4029f95d,0xf12891e372f88f35b7,0x4af543c056805412b5,0x17c4788bae2bc45c20,0x9018c995a1d2f88f11,0xc91e406b8af15d7c55,0x87c8f25321f23f443,0xd28b7c56c3d90f91e0,0xc559af90f91e6baf8a,0x3e97]
set_option maxHeartbeats 0 in
theorem stopl6_26:stopL6 stopd6_26:=stopg6 (stoph 15 491 [0x231a68fe3ff4c664c6,0xdabed9]) (by decide+kernel)
def stopd6_27:=stops 14 [0xb1173272bd51445caf,0x4723c84c515b0faf8a,0x2288f001ce10a67005,0x2553b8005084299c18,0x3f95ea926c2558508a,0x8a2ae20c6f8811bc54,0x271]
set_option maxHeartbeats 0 in
theorem stopl6_27:stopL6 stopd6_27:=stopg6 (stoph 14 567 [0x55359cf31b8fd1de3f,0x1660548ca3]) (by decide+kernel)
def stop_d_6:=((((stopd6_0 ++ (stopd6_1 ++ stopd6_2)) ++ ((stopd6_3 ++ stopd6_4) ++ (stopd6_5 ++ stopd6_6))) ++ ((stopd6_7 ++ (stopd6_8 ++ stopd6_9)) ++ ((stopd6_10 ++ stopd6_11) ++ (stopd6_12 ++ stopd6_13)))) ++ (((stopd6_14 ++ (stopd6_15 ++ stopd6_16)) ++ ((stopd6_17 ++ stopd6_18) ++ (stopd6_19 ++ stopd6_20))) ++ ((stopd6_21 ++ (stopd6_22 ++ stopd6_23)) ++ ((stopd6_24 ++ stopd6_25) ++ (stopd6_26 ++ stopd6_27)))))
theorem stop_l_6:stopL6 stop_d_6:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl6_0 (LevelN_append stopl6_1 stopl6_2)) (LevelN_append (LevelN_append stopl6_3 stopl6_4) (LevelN_append stopl6_5 stopl6_6))) (LevelN_append (LevelN_append stopl6_7 (LevelN_append stopl6_8 stopl6_9)) (LevelN_append (LevelN_append stopl6_10 stopl6_11) (LevelN_append stopl6_12 stopl6_13)))) (LevelN_append (LevelN_append (LevelN_append stopl6_14 (LevelN_append stopl6_15 stopl6_16)) (LevelN_append (LevelN_append stopl6_17 stopl6_18) (LevelN_append stopl6_19 stopl6_20))) (LevelN_append (LevelN_append stopl6_21 (LevelN_append stopl6_22 stopl6_23)) (LevelN_append (LevelN_append stopl6_24 stopl6_25) (LevelN_append stopl6_26 stopl6_27)))))
def stop_x_6:=toC16 stop_d_6
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_6:1094=stop_d_6.length:=by decide+kernel
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 491 491 1094 0x7ffffffff 0x800000000 (ofL [0x800000001,0x200000000400,0x80000000100000,0x40000000,0x10000000020,0x4000000008000,0x2000000,0x800000001,0x200000000400,0x80000000100000,0x40000000,0x10000000020,0x4000000008000,0x2000000,0x800000001,0x200000000400,0x100000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nl:=1094) (nx:=stop_x_6) hs stop_cfg stop_l_6 stop_n_6 rfl h
def stopd7_0:=stops 40 [0xc00e1133ac44c294af,0x2a695f10a378054b2b,0xab28d18558054f23c0,0xa2478028d2aca3621c,0xc596e15bb062cf700a,0xb46d4bf0ad28f27f60,0xcf0ad01b0ef1b51fc2,0xe15a663b0ef0ad01b0,0xa449f1c71ff61b196,0xf80d9e0cf01b3c1dfe,0x1d16fb0d94bfd882a5,0x11dfb3a17fb3b17fb,0x77c448ffb036cb701b,0x1163fec0af2dd000d8,0x602d62347f01b1c1df,0xf01b0c1ce0076c39f6,0x40ca]
set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 79 491 [0x5c5b3caa6d05a0b655,0x9ed3e88b0eaa97eaf8,0x2cf061e0bf0e57d2be,0xf3f3c33561acf97d5f,0xc1a07e8f4f729ff9e2,0x627b40e5c70df9930f,0xfd37fe1e7e7f3ee5f0,0x6c039091]) (by decide+kernel)
def stopd7_1:=stops 40 [0x1fc06c5477d801b0ef,0xde9ca3f80d8a0ef88f,0xf3bca3ca44bf01b171,0x77c48ec2913bc06c28,0x82e47ec145780d8522,0x46ccf00a0654ef00,0x8d99e03c08d9de15a,0xe11b39c02a995e03c,0x7f006ce5788d8a2bc0,0x680f0678c5f82fe24c,0x5a443c2b4028488785,0x79988c5a43bc2b400c,0x7413f12a3f8018b487,0xf0ad0038cf8971fc2b,0x17e15a288f0ad0060c,0xa7c19e8007833c36fc,0x1b1f833c01b495e00d,0x3c7427dd782fc0]
set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 74 502 [0xe7fd9f0c4cfcf37afe,0x88bcf8f8c2fc18ea7e,0x86151d32bea0bd4d8b,0x9c35657c30d7919181,0x36ae82ccaeae1aa186,0x30c8eb89aacdd7aae6,0x8fe7a7bde7e7f8]) (by decide+kernel)
def stopd7_2:=stops 40 [0x2613e9ce3f8005e0cf,0xf80f100cf005bc19fe,0x4fe0f05ec4d8ff1323,0x83067801de0cff0102,0x1e1719ed807833c07,0x52b4c56274bdf0288f,0xd2662bc03a48778031,0x678009d4867805552b,0xb4877803c32bc02498,0x989f2bd0241477800d,0xfcd94f17601064af41,0x60e395e36a30af8a11,0xcbf8a31fc6050a43b8,0x528fe2028521fc2071,0xa91fe29c7f00aae57c,0x106caf48f8af8]
set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 85 507 [0x199f60cd4152ce2c3e,0x5cff682e3e1862e7b2,0x17ea7e7f33c36e33cd,0x4733fccbbf32cf2bbc,0xdee6e7eb930d586fb3,0x6f85cacf2664316584,0x6eee2d7fd8b769e626,0xf618b9edf273bf264]) (by decide+kernel)
def stopd7_3:=stops 40 [0xfe2bc7f8ad1fe2ac7f,0xb84ed0bb48a8f98b11,0x5591fd565217e2be90,0x54877aad8feab690bf,0xda95e36a6d65f801b,0xbf00aba57a40c12dc0,0xcaf1611c72bc31471c,0x43b831428521fc0071,0x90ee491665f0b0850a,0x1de2c22c690ee00142,0xad21dc0157caf48297,0xdd9f400111d9dc004,0xdcae00381047a54381,0xdb95c01811d9dc086,0xbb0832e5d805612bd8,0xb95e0020479d6106ec,0x2036e57803c52bca0d,0x158caf]
set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 86 496 [0x2baaf52fcd5f379679,0x41ff060cf3a9cb328a,0xcf3453796735d771,0xdb3ddfbf39eed3cc10,0xbf6ae9308047b9bce7,0xe62b3ef42010e08007,0xcfb84043dc20301010,0x1ef5fcd7b3cf35ecca,0x9b78a1020e69e6c204,0x1028153d]) (by decide+kernel)
def stopd7_4:=stops 40 [0x5e01594af0060b8ceb,0x36e57805692bc02b39,0xbc02b595e11ef8af1c,0xb95e36f16a57981b72,0x5f0e85df00c5c8dbc5,0x812ef8602e4002e07,0x5f00cd2e400ee075f0,0x965cf00bb2e4070307,0x5d8036d2bd5b45fe02,0x38403ac016e075f098,0x76adbc09b400381d60,0xde075f033326f81999,0xe07580e0ade758036,0xc28c317a0382e3adb0,0x7e000a30477851ba2d,0x7705182747b051820c,0x5182e87f05182bc]
set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 92 518 [0xdb123f1c45c0c4e686,0x98c55535efcb6c757c,0x4a8196d3a867366dea,0x6525d9f273c9bc30da,0xe4b9b2c46c4dbe750c,0x60c0993d4d1def8baa,0x55005b08ef802b092e,0xedbc72eea7871d4f63,0x16fc]) (by decide+kernel)
def stopd7_5:=stops 40 [0x146c0ee0014608ee,0xbcb78b91fc28c36cb7,0xe015c4af8bb1fc28c2,0x78036f23c00519b799,0xf4015d4af00146ae66,0x427c3c4317a4ae3811,0xbc3c6613f17a3f878f,0xb95e00dccaf3733712,0xbd6c1e26e2679b8ab,0x6001e267c5f8fe1e38,0x5e003483b43649076b,0xb2484b24662bc3dc11,0x3483f07020d2138041,0x691d0fcbc1a41d8e8,0x1829e41f8001069096,0xc17d0d20fc0d9241d8,0x12e800690760690b8f,0x3813a90990220]
set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 130 538 [0xba0d9a534bafe4169,0xd2d1acfbfec5400e40,0x47c05d099f18b2634c,0xedab9c285cda6a0174,0x3e98433523c6132e7e,0xc6732642d3c5999c31,0xda6956ae3b6f92fcd5,0x565f7dfe4b1577da58,0xdb62e5ec98fbe39e9c,0x95298e7b16939cfd6d,0xd4b7eb6acbf3f71f83,0xbe0be7eb68aa7d868d,0x1ecb1d4f690]) (by decide+kernel)
def stopd7_6:=stops 40 [0x381484a8702bd212a,0x220d2f800275212e0,0xee0f70457020d3907d,0xec0ae20d605f029198,0xe1ee58af0122619e1e,0x257a00f72bc3de015,0x5f1823f80c120ed004,0x5792be43e2bc3dc71,0x17b1863f800cd90768,0xf18a3f87b982bd5ee4,0x2bc0082c83b402be95,0x695e2c241a57b60f7,0x1eeb8af0041a57c639,0xe1ef19657c6487b95e,0x9a3f805812bc02bf95,0x9cf19e3784294997d1,0x41cc1ce007083]
set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 102 555 [0x884c85f34f69176d25,0x36333ff5e32dcbec39,0x73553c5a7d30c2c0de,0xee878b99a1b7eeb099,0x265b484898137b861a,0xfda600b81210e23b86,0xb5e7dbd688ca9fbf1b,0xbe62189af114325fd9,0x2e8a4402e8345b66d,0xe17cfbe7fb2ca47eee,0x56ca47f]) (by decide+kernel)
def stopd7_7:=stops 40 [0xd23c41c515e0160caf,0x107caf41f18578041,0x457801c2f673c688fe,0x7ac614e007acaf17b1,0x4a71839a53801eb29c,0xb570cf0012e1d60073,0xcafb8f8af00b0a5780,0x58b2bc02c495e0161,0xc130147580085b8770,0x40c5d82385df609f2f,0x4187584ac5c840c5c8,0x77d82176082083ec10,0xd68bd000821d613a1,0x2877800568cfb5d09f,0x694a85f88e942fc364,0x203143f4606287]
set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 134 567 [0xc5a0b36caa2e6d3f59,0x2c16cf3e4f32beb282,0xb4575845fa3d95590c,0xf3cb41539d7a3bdfb0,0xad3548a95692fbf644,0xe2a18e6acb33185e6e,0xeacd6667b16dced353,0xe360bf7cddafd4c2d7,0xef7fda17c74fb86738,0xbd9740c8f9f367a1a,0xa4bfc5fc564dd2ae64,0x23b3f9cfdb53f13da9,0x1dc717f1]) (by decide+kernel)
def stopd7_8:=stops 40 [0xf52b70c5e800c50ef,0xe943f43642876d20c5,0x18a1da18a543f4308,0xef041d65f802958ed0,0x1e987d14cc57822828,0x203f4fe005811e4a81,0xa042261bc083f4be04,0x9c0071604950e0530f,0x2077960428ee000a61,0x6d4205f88e902fc364,0x81de203103f4606207,0x642076d20c40f50018,0x1aa103f4308e903f43,0x5f80ac40ed001881da,0x4051de4b240bf0df20,0xa00b1a40ee2198af04,0x41b2104b80023c412,0x423a40fe]
set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 187 575 [0x498024e17fb3fb153d,0xd42501df76d093c278,0xea4b09487b1861288,0x55425011c25404c253,0xc54095404a61c9a653,0xc2570aa27ba12b0771,0xf612486535542520a,0x68653984ae0258012a,0x12c80938739f552e12,0x5849c13f9c24f06a2a,0x284940509206a2e5d,0x7cc9a12d0665fdc25a,0xefcc43f3096c0b4cd1,0x309682b84b8025b1ae,0x612f0f7096c04ba29f,0x3bb4d5fb2e12e8559a,0xc7769c7b425f09ee86,0x97c7826011e9abf5d,0xfd8e131809884a1308,0xf75dc77426214cde65,0x99447098c2bf613204,0x980063993d5b213200,0xc013c26109e5e13300,0x5d3772fc879e65fd84,0x18eeebcd]) (by decide+kernel)
def stopd7_9:=stops 40 [0x808606209602a840fe,0xbbb06207f021018827,0x29020c413400083104,0xc23a413c041b2104b,0xc1881f808354209e02,0xab104b00020c412ce,0x1be40fe043c620fe00,0x21104b81088c413604,0x4104b815e10412e042,0x903f800e04412a0008,0x4331dc0880a3b8112c,0x11e4a900218792a04,0xb12f900e4c0932400,0x133045f09982247f20,0x1124b900218492e,0x201c08625409084ae4,0x9d024232f9032047f,0x97c8024c11fc807021,0x80fa400012c438113b,0x8000e04952005]
set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 155 615 [0xfbb1cda76a27f33fdd,0xd9a8e58aef9dc76687,0x897513e9ebccb3c91d,0xd719ba59ab34cd978e,0x6f6ea53ddb33fdd771,0x29eacab9638ecd3c47,0x8e9189ead5c734710b,0xd58e3b00e43a94e3ab,0x5f080721d4770f2194,0x7313cf2f0d2fa69788,0x76dbb0ed3a9cf3e45e,0xc3638ed3dca4a02d8,0x35131cd4fb22bf3f74,0xe65fa1e5b59347639e,0x109a7b9b0c]) (by decide+kernel)
def stopd7_10:=stops 40 [0x244870c6822fa34c7e,0x851dc0010cc9dc8000,0x4245d16e12218bd400,0x770258f347d19a862f,0x20910418fc12d09104,0xe09104e8f61c12208f,0xa0012208ee0910578e,0x831e349d096823c692,0xb1e349c020c78d2700,0x1e3495021878d2540a,0x6347e000478d2540af,0x24693c4c0831a4f035,0xcd431f8e831a3f8106,0xed349e520418d27808,0x68fc1c0831a4e01061,0x6349c0220f346f3a0c,0x92e0441f58d2380b85,0xd1fc0b11a3e8002886,0x11a3782c4d17c082c4,0x10d697dc8]
set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 150 642 [0x4c9c6e28d6430d4745,0xf69a99a9ebbeefd32c,0x4a0330351ba033037b,0x19c30e516224d4759f,0x219e6471df04f1d415,0x67be2f36f3655fbe2b,0xefd99670f3b728acf3,0x919f93c8ed3d35d8d4,0x980cc0defda8dd9b2d,0xf23b4f6c4d76480cc1,0xcb3df77b054c5c67e4,0x9a59188c5dccc77c79,0xa4d5ce785efce7bbfc,0xcb47df2dc65b4f8cb4,0x96]) (by decide+kernel)
def stopd7_11:=stops 40 [0x15e24692e041f268fe,0x408dd4be000891a4b8,0x3e8121295c0896cd1f,0x2a1c09d1a4c810f79a,0xe003811a4a8702bc69,0xe1270468fa045ca68f,0xd60851a3b802804690,0x520010689d600a5411,0x2083643c94821818f2,0xa7b063c7c820d50f27,0x8002ac7929000831e4,0x7587c9e2ec104a9e3e,0x75820a53c75822433c,0xe3e861e1cf3add0c3c,0xcf1760837cf1f60bf1,0xe8f1d6d9d1e3cc37,0x765ce78b3007873ceb,0xe2ec10429e3e9644f1,0x8f663ac11e14758cd9,0]
set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 97 654 [0xe9f82950cf4fc14a04,0xb2cbae852c002b0cea,0x8179bbae360a2c474e,0x14c05799e0a600a14b,0x2990ee1d49852c299a,0xa97e14d0679b55362c,0xc5f3b450a6833c9094,0xcf3d483a166edfbd78,0x5fb31990a6873b66f7,0x45e4dccdcbcdcf3318,0xbc90542fdcd4d59]) (by decide+kernel)
def stopd7_12:=stops 40 [0x55051cfb059051ceb,0xc28e7d82181851d29,0x4086064b6902c877f6,0xc57d2745bd27418f7a,0x477d2e85fd2ec5fd2b,0xede85ff61ed2fc0520,0x2d0d92b1da1890caf1,0xf1c083644ad3020d91,0xd3ec364f477ba0d90e,0xdf45fba11d2fc70211,0xc702a87d86a9d0df11,0xea7427ea7a2fdd542f,0x62f44d4317a0015433,0x81064c4006ac769078,0x4d7831da16218bd1c9,0x4b79020c7ea60dd0fd,0xbd0418254fc0098106,0x1f218]
set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 247 667 [0x9b45bf156d76797797,0x527eabe6c8b6679fdf,0xd0e3a86f6abf65d0dd,0x2e5a79d46ac33d9721,0xe9e1f85e3e44af6356,0xf9b3a783f63f70d3c2,0x2ec3f7a2fc90e5cb0d,0xd3b6ad097a97e6abe3,0xe0974375515cb9356a,0x7a88715564c84ae602,0xea2f6729cbebcc83a7,0xbfddf692563d357ecb,0x36df83771dd17f692,0x2362964d4481d2c033,0x782ec7fc89eadd326c,0xc738efa81838782e19,0x5a0e9a8d1133f7c9e,0x50d4fc91c30a1a168c,0x76a4ab58d5de4b6933,0xe869ec61a6b78909d6,0x769f1f60d3d6d58b96,0x8ed3c72da2723fede4,0x17e56544f44c37e6d8,0x17ec72d493aafb]) (by decide+kernel)
def stopd7_13:=stops 40 [0x3f7b06247eb40418fd,0x90cad743031de18974,0xc0c768e0430325218,0xd041bf1f83037a3b5d,0x1939640831fa1837cb,0xbd1fae84063f470210,0xfe18bd04182d4fc101,0x741961fa1260831fa2,0x3ec1600c7cde0cb0ed,0xc77801c0832563bb06,0x429fc0037a3bc03a0,0x8cd862fc10ac97e083,0xc57820c28ed0410e57,0xbf17da45fd2c85786c,0xc2065dd21818eda550,0x397f9029caf0148af0,0xa73f46060a73b6a05,0x4c86]
set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 279 696 [0xfc9e8bf62d2da1ff6,0xd337bf47eeaaf98e7b,0x9fbaaaf993655abcec,0xc48edd799b4ddb3f48,0xdb3559771edfa4cc73,0xd3c3b226991aeaa2d3,0x3c796202b9c72c56ce,0x71ddc7e2069dc72c75,0x1981b6a43b468aced7,0x91e7964b2406608dd0,0x2e38e80cc193559e3a,0x329d545a58f12bdfd7,0xfdf3017073663c3052,0xacb9133e42a0716ad9,0xfde652d79088a4f716,0xd97d79a02f25feaca5,0x48f4d5fa6ff117491f,0xea5ed6e59528d4425e,0x2a5559becb16ddb58,0xaa3878d85c8f1338ca,0xdf8e1e362e2c646a27,0x5c911795ad2165451b,0xfbaf3b1a2b4fd456ee,0x7c2e82dd0f1b89dd54,0xc3070b1594dc68aabf,0xc6e563f85d05a062cd,0x3557069587146e9be4,0x3496aa3a1a63]) (by decide+kernel)
def stopd7_14:=stops 40 [0xda18814af0c14eb0fd,0x587686c9a8ed4c1b21,0x36a3f45f53063f4364,0x606a876862bd2ec5f4,0x7a5e861532f005423c,0x8ede418bd0d88b90c3,0x6818bd0c12a5e004c1,0xa3b433c317b1aa18bd,0x60a52b4305295e0036,0x78303223b540c0c768,0x4346b97ac8317a1bf1,0xc4bc0c2ae5e860bd2e,0x849862f46fc317a187,0xe3f903862fc0065876,0xcbe4271fc321397e40,0x2bf1fcafc317e1858]
set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 179 728 [0xe60af532b3df43569e,0xe6db5523db454deae5,0xfa1da81cb36afaad32,0x6ab297342fa1cb49be,0x35e252a57af55a1a6e,0xf3b6436f9cdaa86a90,0x382d0357ec347ea65b,0xabb686eab60ddefaa8,0x50d72df933beefb186,0x515fe5364df7d416af,0xba1abe87eefabea4df,0xbe6f36f83f63bb6fa1,0xcefe2aad3204caa44b,0x43437c2a3860a96ef3,0x337d6e5ab763d315db,0x9d57ce6cb6454bea9b,0x566caacd306]) (by decide+kernel)
def stopd7_15:=stops 40 [0x62fc304297c1a618bb,0x4568438de2b23f8ac8,0x474e4106c828e94861,0xa53d830a39f2083541,0x69020d912d000830a3,0xad27418f51d481064c,0x3b69058863f6906f47,0xdd0fda5d831fb4af06,0x63f69162820c96d20,0x64b41065933f49041,0xb4fd3f50418fd01481,0x91290c3dbd0fdec187,0x3d1dae83643b47020d,0x8475393f70418fd0d9,0xf47eba0c23a7e8e041,0x4e41060b5a89e0611d,0xa2fe1aa1fa08cfc354,0x8e041aa27235e0831f,0x1da1aa7a3f5d06a87e,0xbc1aa]
set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 268 553 [0xb1a0b985b94dcd951d,0x1f6dd8c60505ce2d6d,0xb883213004f09382a,0x6109e127855dfa1748,0xc6b93e4a97e1690642,0xcd91650ba80b159e76,0x1358d4f10b372c2ea1,0xec06ea85d615d39776,0x77055d970a9005da02,0x8505de02400ac2eb01,0x81d0a0a4433742f00e,0xe0bc805e202401a85d,0x7a0f530bb43b2c2f31,0x7435617a8f43976ba1,0xbbc5826c1eb6ac5cb,0xb0617b0f7b1a787e8f,0x5e43517e0bdc3b4f8f,0x615a00a481ff60bd40,0x4f7769ff6769e17b8b,0xc2f0017c0f04da31db,0x30ac405e802f306fc,0xae01ff60be82785f2,0xe0ae07a2fd8b0bec5b,0x609b3cce7b85f63d87,0xac9aae313c2410a85d,0xd4f090405d83d0a906,0x2fc01768a66eb2eaf,0xe385782ced3c3b057c,0xaf8782bb1609082bc,0x771f82420ee385f81d,0xd18cd01985a7fd9dc7,0xcc3c17f064dcff142f,0x82c2018000bfc7a680,0xc06063dc302160c045,0xf0b005830501820090,0x24306ab0c003a18308,0x3306430809ee860e0,0x1db0c043a]) (by decide+kernel)
def stopd7_16:=stops 40 [0x434354e86ef60d50dd,0xc7c820c70f90008354,0x7cbd00381064a47760,0x190a4bd00e831da187,0x5ede0c88ed001bd1da,0x7e020c10a893c3770c,0x7e821590c7e820c10a,0x1ced19b0c5e8cd8644,0x51a18b90d98ad04182,0x1fb483643b4346c97a,0xcf9a41aa1fa2fb483,0x1431da1840cb9a4184,0x4317b4890431fb48b,0x865932f69068db3f49,0xc5e9fa862f40520c76,0x29cfd0d9029ced4ef0,0x39da1aa0539fa2fa18,0x2543b4310295a00305,27]
set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 304 622 [0x23c186080d0ba823be,0xe8f6301983a2866861,0x2c066017f8142fe017,0x18500c20060e030508,0x12c30301770b2bdfd6,0x8742ef16fb16c2c30b,0x8027ef9860839b2185,0x860a050c307b8b5617,0xaa1870efba1868565a,0x6a2c75730bc1878365,0x1c06202385e63d0ac4,0xe9ab6f7dd0c3c2b20c,0x405e8299bacbabf7d6,0xc4c06242dba18400c4,0xeda99a18a0f7bf8d50,0x8726a3159db8edb334,0x41898769f6d9f7a0c4,0xa8c56669df3334ea0d,0x51a5a0b3427aba9b6f,0xc40061802f8015706,0xb0be40b9646f7e1888,0x74bd0d57439550c282,0x8b0543150addbf15d8,0x72cdaa4e51b6c31701,0x5bbe868ddf0630034,0xa018b09707d7b18632,0x39d618e03618d8d431,0xb0c31d018c836a862e,0xe87e0c6c1b6fd0c680,0x3f431816fced91e3b7,0xb6c8c90a34d8a1ba1a,0x3841db0fda71eccb3a,0x80c700b0c782bf7bdc,0xb7be378640031f018e,0xc845bf20f5df743755,0x442d9aab6151f50dd0,0x8c4b5507a0c841be86,0x2d586ac32406f830c,0x864403150cfa6f8325,0xf55864c129ab66]) (by decide+kernel)
def stopd7_17:=stops 40 [0x2f43644476a80d90ed,0x93c4bd0c57a5c9fb86,0x6374317a2fa00319a1,0x46bc3543f4305ad43f,0x76864f5a87e8d7862f,0x4334006a876864f3a8,0x14063b481c317a0035,0x5e861632f0321397a0,0xad11f81a618b92bf0c,0x429781821511f8184,0x8ac862f45643223f43,0xb40064476863f9447e,0xb78af135745b860872,0x83fa13e004d411de26,0x687cd62f4104ad63f0,0xed000ab124b6f56247,0xd62f4156fc7e3a1958,0xac5ca5e86f]
set_option maxHeartbeats 0 in
theorem stopl7_17:stopL7 stopd7_17:=stopg7 (stoph 178 807 [0xe86ae35536cdf515db,0xe0577fc6f281d0be86,0xd436c6aa28ba6d8caa,0x89f475696db3cec625,0xa1d4f51cf058eb9e9a,0x1b542ea8a1c5c7cf21,0xc61a4b5fa95d63a66d,0x357aa0dd17c9e862b4,0xab3510ca74dd7beeb3,0x6976da7be6f28653a2,0x1d63b068891aedbdfb,0x244965f6adfa589893,0x623a741a79d5fa9d2a,0xaefd45430f3cea5263,0xacdc404c9b349e7352,0x2199d092af06d99d0c,0xf4c4fdfabfc9bdaa6f,0x37269bcab29]) (by decide+kernel)
def stopd7_18:=stops 40 [0xa3b4b04115e4b358bd,0xbdc2b1d35b315e0ab0,0xa00170ac94f0add0f9,0xa26b7ab1da26aeab1e,0x4b2b58ed0026a0ab25,0xe05592920fadd0dd7,0xc015bd1da01d563b40,0x1da33758bd0410b58f,0xa99dd5b315a5820ab,0x2cb95e0031c11d6001,0x2c4f38998af8df1fc0,0x744cc7260579231c08,0x42ec00e4c09231c981,0x5899c9de001623af17,0xf0b1e85fde0b12bc10,0xfc2c4ce4af00082c4e,0x2bc2c6384bf3250b12,0x238c7f4c6f25e800b1]
set_option maxHeartbeats 0 in
theorem stopl7_18:stopL7 stopd7_18:=stopg7 (stoph 157 685 [0x1544f1660d042279a6,0x1454182d3cc4e9867e,0x5f2fe5c34202ab0d00,0xb306863928eb99adeb,0x1a287798dfb0d10165,0x4b93068c3df492b332,0x3440389f2f7d9b79ba,0x1cc3430189e186274c,0xd1c0b8e2e38aac345,0x25b4dfe17ec717f0b,0x65ed2869403491a869,0x600d28069612c1a487,0xe106faedea1a68e61a,0x3481ce89f2e1a70d42,0xc27bc1a4895eaddb74,0xcb86a2035001a500d3,0xe96ef99f9d586396e9,0xd4c2bf06336e5c3520,0x6a4035501aa067e70,0x5b33a1cb55df]) (by decide+kernel)
def stopd7_19:=stops 40 [0xc7fe40ba1be7de08bf,0x3f823f12ff97427cfb,0x60598ef4c0851da7e2,0xccfe041c257a6cc57a,0x48fe6808254fe68083,0x54ee0430254ee34104,0x30ef0008254ee05782,0x7c97f783e4af041f2,0x87c8c2bc0020f93bfb,0x2fc007c95e1161f25d,0xddd891beb323f82599,0x92fc913c97f1ca48bf,0xf680ba1be4f23f8227,0x1ce3f806808cf69d09,0x3a47f3f31fc11f997f,0xaf044b31de0890a3b6,0x2598]
set_option maxHeartbeats 0 in
theorem stopl7_19:stopL7 stopd7_19:=stopg7 (stoph 148 690 [0xcd6d25cd6cd1f4b5b4,0x301a783069602e2096,0xc34c089e1a800c5435,0xb80b8806ac035106fc,0xd387357ed3c35501a,0xb182e3081aa80d400b,0x625f43590e8b0d606b,0xa6ba1ac8f0b0d6800b,0xb755a2285fbf7e172a,0xd6c1858bf4aafd8e58,0xb31835d129835c010,0x6b7efc19adaa10d78,0x3d2d1f76da06b40358,0x9d0d8006be0c2ec19a,0xacb34d1a69acfcc9a9,0x61af00d6c06c403610,0x839fbf0bb79921412a,0xb184f161a100d7c06b,0x1586c03dec36401]) (by decide+kernel)
def stopd7_20:=stops 40 [0x896ceb00089bcee,0x2d491c758fe0166caf,0xf1290457c768fe0070,0xc778dee890cafd598a,0xee7414a57821014a67,0x43123181be578219f8,0xb918478c1cb2b47027,0x29c614b95a30974ad1,0x4e4ee2e7185394c8c,0x10acaf1270430eb043,0x866c615e0860429dc3,0x81061884e99020c33f,0xf0285f8ee051bf1fc3,0xf1dc0af7e3b813afc7,0x106f9f70837caf000b,0x7de0df2bc37fd17e38,0x23bc006f95f1e21be5,0xc814]
set_option maxHeartbeats 0 in
theorem stopl7_20:stopL7 stopd7_20:=stopg7 (stoph 100 869 [0xab4e63ead3cae39bab,0x653c713e38e1054aed,0xf79b2cf26655b66355,0x6db37537b7adbe7cd9,0x462d0ff563a7a1014,0xe99fe56d13559a602d,0xb40d671602d067176,0x4f750c856d07750cc8,0xb3432d9f54e80b419,0xf4313f55a4f1d98543,4]) (by decide+kernel)
def stopd7_21:=stops 40 [0x8b76409d1ee36220bf,0x778d88fe086c4bf64e,0xe9fc019023bd902bc,0x7d97e0888441f60841,0x8de8f71c084464cc42,0x5884fd2bc108147688,0xf9110bd1de38108849,0x1763813a1099821180,0x210958e05784256104,0x9d083bcb0c117e0070,0x23d1df1e63f9618ff7,0x15f1ea3f8011e8efbc,0xd8ff1f23fc7b8fe233,0xf027416a7f04785dc7,0x53b82d473cbe7416a5,0xf3ac0020b53b815e0b,0x3a17f2fc0021e]
set_option maxHeartbeats 0 in
theorem stopl7_21:stopL7 stopd7_21:=stopg7 (stoph 145 871 [0x306e02c5553836f064,0x8372076d06e225ca9a,0x101b80772e4c30dcc3,0x7f06e60cce1b680c37,0xc7fba18e6572e1ba01,0xae3baae3868eaa6f1c,0xa036d087b51aac732a,0xdc3d3405a01bb0306e,0xcac70ddc06ea3de386,0x585a1dd4ac70dd818,0xdd4e6ef6c16b9c70de,0xf20c1ba8171f9d9942,0xd3f0de806f00c56506,0x59941b80777f86f425,0x676eee9a2baa2a363f,0x86e83d34d30a1bb08e,0x9837b1e2aeaffaf795,0xedab263437b0cfeb62,0x13bf]) (by decide+kernel)
def stopd7_22:=stops 40 [0x5f8bfc7e97f785fcaf,0xe578bfc8095e2ff1fe,0x6e8b709304e8f7002f,0x8ef33b1fc119d97e12,0x8bf0012608ef093057,0xccf47fbce961de67a0,0xb051da4bab0bd9031f,0x1c083552a5998af04,0xaf603ac00e041de950,0x582c1d0fb05db01f60,0x23003813a48c002c07,0x812ef4042ec00e05e9,0x22593ec00e0875840,0xb1c0b31d63810a3ac7,0x5ca5f827c558e04f8e,0x10ef99e3bfd09fec,0x15e09d0a3bcdddd16e,0xeb3]
set_option maxHeartbeats 0 in
theorem stopl7_22:stopL7 stopd7_22:=stopg7 (stoph 211 892 [0x765c06611bfdd75997,0x4ca88b1fdfeccbc6ff,0xc85e5192c5e521aed3,0xc84bd207560c1c2f28,0x23df2c85ed0056105c,0xfd14d14dce989eac3,0xc4d04aa658b84cd1be,0xbba1b7756384cd3b34,0xd6b7d6bdea2ed28539,0xbcf16a8b2fead56ca5,0x4f7f7cd3cd05a161b6,0xd9d4debcdca9efcd35,0xc4a0e65639b42fd6b,0x58a01189485d361355,0xa37f731683d7a8b498,0x6eeea1d2e2b7e5ed44,0x92ef389f741c36f918,0xb41d63a63a9c6a4526,0x2519347d522148f526,0x273536609594429644,0x41547173e6f45fa3e3,0x68c64d2a9e864d78c8,0x9ab34caa379aefcc53,0x73ca5d0b97d7]) (by decide+kernel)
def stopd7_23:=stops 40 [0x8295ae8515e0077c8f,0x6e48f00396568e5c,0x6f16f14578dcace91e,0x17a147792cfa2fd67c,0x9072b7d0a2bfd662bc,0x25d2b4976424bd25d,0x853b873c515f216378,0xa6f25ede19b2bc15e0,0x52e5694bc8795b21,0x729c014c94e00a64af,0xb425d800427277002e,0x10acaf0024e08eb04,0x410a774888fea3315e,0xe0066caf913445e800,0x295e0850ba9d68b315,0x5f9821caf1251bc109,0x3327c9]
set_option maxHeartbeats 0 in
theorem stopl7_23:stopL7 stopd7_23:=stopg7 (stoph 128 715 [0x9717d7fa9f4cdea7c7,0x9f53dcc93f53cd17cd,0x89e6e75439408ee399,0xa69fe8bacb8b1c4f26,0xecf742aacf3343760e,0x4ff59f53e3ce22f987,0x676dba189076d9bdcd,0xd9eb8e6c5fff30e5aa,0xa06b2aca69bcda1732,0xf60b712a1cd3199c33,0xc985438b01b084ae49,0xe1b10ce49fd0839401,0xe03960ecd561ca8169,0xcc80e607b8b0d58072,0x1b20561]) (by decide+kernel)
def stopd7_24:=stops 40 [0xa0657e65012be4546f,0xfc02d291e0168cafcc,0x9b4515e53628af9171,0x4ef1118404f79191fc,0xc6f0020404ef110840,0xe2e914578808a2bcd0,0xf23a3f911e22ee46c7,0xc33c9f91f1fc88da13,0xa72be48c7f9211fc88,0xfd605f080fd607f005,0xb80309867086130de0,0x26c3c62181fc5980a3,0x5c221302097088cc08,0x2f981014770010c082,0x815c800302497099b0,0x2c608713bb02f9085,0x635817c80]
set_option maxHeartbeats 0 in
theorem stopl7_24:stopL7 stopd7_24:=stopg7 (stoph 111 922 [0x4d45cb97fd1cd57d4f,0x48cc7e78c8b8e98ed9,0xedee357fbfbcee35a5,0xbd03e993eb8cc93f7d,0x984739f5dc293d3163,0xd0c7fa97f3c713d8fe,0xadb26f7dcb05dd4fdf,0xb3adb7fe6016c47ed9,0x83890c67dd195717cc,0x9e494329abfb867238,0x255c2ae81]) (by decide+kernel)
def stopd7_25:=stops 40 [0x301993b900060890e,0xc0024581dc8180a3b8,0xee00a181a439095815,0xa3b40626075b01468,0x1a3033d807095e998,0x95e252c0af604851da,0x1981df0bf303ba12d4,0x96301476886028ed85,0xea087081f4002103b,0x83c3e8208207d04184,0x4a040fa09f081d410,0xb8004207504201f67d,0x472fc324e17a5080a3,0xc9387c800819277842,0x6116acbb0848e5d840,0x61280649f613e0649d,0xf86492497a0020649d,0x3ac7f9c48e4]
set_option maxHeartbeats 0 in
theorem stopl7_25:stopL7 stopd7_25:=stopg7 (stoph 135 936 [0xc5777263858c8594d7,0x357330deeef9961950,0xfb00e40e389a656326,0x6a64bfe929325f5492,0x3f79e879cf8054b5c3,0xbb2a5f61980d7380d5,0x1ad4d9f80d0e1e7b6c,0xfb4326035a96443af0,0x7d78f1c44ca61ca71f,0x32a4ba7b9bf340c97f,0xe6d39ebcd1f8f51625,0x78fd161b0cd64da975,0xa49b43819368df17a3,0x6a54e32a6cf4321b97]) (by decide+kernel)
def stopd7_26:=stops 40 [0xc92828ed9c00324cf,0xd2ec213e97e50b1caf,0x4027cbf08b5a5d8427,0x10e04f9f200204f9df,0x12804f9f613e04f9d6,0x38004f99e00204f9d6,0x5027c51da02d04f99f,0xfc27c515a01c04f9de,0x12497f3820837e71c2,0x17f3800433e75027c2,0x41168df0832d1de72d,0x77800968cfb41f64f8,0x5cbf0a9285f9c0cb28,0x3850ef1070a1fa502,0x77840eb2fe80c28778,0x4387d940892bc21414,0x9c1041b73820c3ae70,0x4e08f0db]
set_option maxHeartbeats 0 in
theorem stopl7_26:stopL7 stopd7_26:=stopg7 (stoph 232 961 [0x5cdcf5dd3aeb9920ea,0xbfeda3cb0cb9b88586,0xc7d793362a53f8fb1a,0x3c95034f4df984374d,0x343929b8868dae7289,0xaeba430d10d1bf30c4,0x52bd0d0856a64341b5,0xea678e162a9938697f,0xf6694fea055dd0c32b,0xeec7f38e32e98b0348,0x5e7564b0536e47e8be,0x3748bb32b3f4c96430,0xcfaf8e62b46c56a9d9,0x5ee90ca42b9f7ef3e6,0x1804b8d79d5d86bd4e,0x666af52adf549e2dff,0x763af5397347e5c9c5,0x39bd16792ff674c8c5,0x4819cf4957bc78e73b,0xd7a0e17ae4e1797250,0x205975727352e49cbd,0x4dc093091e88d13b05,0x374e99b05d4bd31aa6,0x31ca362f3a266]) (by decide+kernel)
def stopd7_27:=stops 40 [0xdb9c13e1d610924bb,0x875ce081f66dce094,0x6bc21d73800432e700,0x610e5a3ec221697739,0x86d841168db0832d1d,0x42d1b613e5a3ac25a7,0x968eb09683ecdb09,0xc24929c3ec004b4658,0x2a4a1f610e065944a,0x1070a27210a04b9f61,0x10e144ae81c287d84,0x840eb2ec25018512b0,0xac221797613e082895,0x1dc10a0449d610a0a3,0x1bd97623e10bb00582,0x9be842ec0041843ac2,0xc7d841878eb0833a5d,0x659de0021e3ac2083,0x10e]
set_option maxHeartbeats 0 in
theorem stopl7_27:stopL7 stopd7_27:=stopg7 (stoph 240 995 [0xa0257a7e4e68fd8a85,0xae70fa007ce356650f,0x8cd6a1f3043c966f18,0xa9109b3331c66b530b,0x989b0fa8183e918d56,0xa02be68c4fde7c4d99,0xb407d80c1f580e4552,0xf19151331bb21f700f,0x7d8322a307d633c3e,0x67c839157bcfe70fc0,0xfac7b961f80c8ab9f,0xa9b3f22ad43ef01f68,0x7dc23ecc1f660e455,0xcbd760fc8443f11915,0x9c25845ef080931a97,0x286ff0fac2e59d96aa,0xe483f30aba2770df34,0x14b0fb01e2a8083f40,0x681cd968d92a2d1e9c,0x700c54d12922f6e41f,0xed883f3060fd45fe1f,0xf5e68fb07e803ef085,0x92e8083f60d883f61c,0x1fc00fdc7bd5dc3f00,0x64a49b107f203f50ee,0x417d787e203e9062f3,0xa68939352f61fd00fd,0xebcd1fcb21f900fa86,0xa60fec1784debd9d4d,0x72f3737ab3d66f5ecc,0x337ccbe59998a0310a,0x4de9fb87f825f52f8f,13]) (by decide+kernel)
def stopd7_28:=stops 40 [0xc3bc204b97e102a4bf,0x38b0fd0820e1fa1061,0xef381f65fd0385f84,0xd9c585ea6385e80087,0x5dcfd086965f9c545,0xe410bf00105dcef082,0x2477b4085f804c10ef,0x814a578434d2bc004,0x3aec041875841030ef,0x2dcfb094061de1062a,0xb9648fe10b24bf0820,0x4463dd9042dd904107,0x8410a8fb082211de10,0x8fe002083bc27c1077,0x3ec6447f083225f908,0x8b0ef09f161de1162a,0]
set_option maxHeartbeats 0 in
theorem stopl7_28:stopL7 stopd7_28:=stopg7 (stoph 244 1021 [0x7efcf1e6f43f77714a,0x67ffa1a47fb13748b8,0x7df071ea9b8f8b1fe8,0x53de21e6586eafac35,0x57df61a2b2d03372c1,0xee9a3c5867a5abac34,0xde61a7978ff4c2f2fe,0xcf8bc798f125cdfdd3,0x64f740cdf9c503f767,0xccdd0d9fd717f7c7fb,0x34e6f4d3dd32fe860b,0x679f62637a7ef4f4cb,0x9ff75599bb26e6e72f,0x3dcdd25a18564dc34f,0x25ea3a5869737b90e9,0xc525c93482e937bfd2,0x40621e9636461bdd3e,0xdfde3f9abcd996b861,0x9e18df9fb2f14c7c0c,0xb93eec8a8e1cf7b1a8,0x4cf31c3fc50188259,0x9c34c97f7378f0f343,0x925c3ede8705cdc3cf,0xba0e1]) (by decide+kernel)
def stopd7_29:=stops 40 [0xcbbb00021d6102ecbb,0x22a3ac60c21661052,0x5e002223bc21a397e0,0xb0891bc204495e1051,0x5821d612617613a10b,0x8b041875160870fa00,0xea2c11e1f4582083e,0xfb3e8b04a07d1609f,0x27421f4582223c8b04,0x802c10ea2c1261f458,0x875840b92ed0041875,0xc70758413b2ed0000,0xa0011c1d6104383ec2,0x30870434fa082ce70f,0xb087029cf31790870f,0xb08702a4fb087032ce,0x17641210e1f6102a4b,0x8242]
set_option maxHeartbeats 0 in
theorem stopl7_29:stopL7 stopd7_29:=stopg7 (stoph 307 1055 [0x62eacf3ccdc9bd79a5,0x7bee6d50f11917ec53,0xa232f525e8ed45377,0xc34478bd5054f9ddea,0x9bd7a242175c3137cf,0x4fa9ecbcda024845fc,0xa5ef157bfbdf2b5af4,0xe5d8c9cbc244789116,0x307190f295eacdd905,0x329132d054e1e9132c,0x53e368d2d7058f264e,0xe3a8df1d5ef51b321e,0x9a96261b7c4a66c339,0x43638ef215c9b37214,0x4f2f254165d3664665,0x9109b4e4c9c9d6af88,0xbcd2f3d7b3c961e329,0x367b3cfbfbe43c9b9e,0x7a4bded6b467df30c7,0x253ad129951a0a85f9,0x50997a4bf429294e7a,0xc9d5089122965a5291,0x3245e8cbdc093094a4,0xe7372e29992bf4d182,0x6523270bc896a80498,0xc6d012b2d69a829129,0x970f9f8608dc09312c,0x8ea4c6cc4a7e49b240,0x678a89e4697009715e,0x128e3d394a9cb46993,0xd5aaf4466e3d930126,2]) (by decide+kernel)
def stopd7_30:=stops 40 [0xf610ff4bb0870ff4fb,0xc3e4204b97610e04b9,0x1870eb087091f29821,0x61041c3e4208387d84,0x8758438b0f90871e1f,0x40e1761281c3ec27c3,0xace06c97610e07d9f7,0x292ee49c21760021c3,0x2b085d805b10875849,0x61060f09d67fe10bb9,0x3ae80f09761040f09f,0x965dc96842ec0041e1,0x5dceb08205dcf9086,0x5dceb09405dcfb09f,0xf69827c3ad4347b001,0x894bbe410bb4c1281,0xbbdc10bb009821d61,0x681]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_30:stopL7 stopd7_30:=stopg7 (stoph 365 1145 [0x9b3c5024c6a9025c6b,0xbf01a74d9ac2a6014c,0x41302764049837366e,0xbb22433f39ba2e47c9,0xb82655e9cf55feec7f,0xa2295294a4d4a9e404,0xc07905f30929492544,0x7380f2370c6ca2c08d,0x980970031044a3024c,0x9ce049897f9cff8d47,0x392af92b10a7163545,0x1b2c6a94932278468f,0x12e23c544a528d0a1,0xcec9918a04983c5915,0x272554b22a37df2c5,0x380f2250cf2d694f3b,0x7024c19236a48be397,0x80971ef5a1e3e4be73,0x24c192366ffbd4bffe,0x492afb9e564b14a0c0,0x4b16a6c4fca491e55b,0x96b93840899172444a,0x409318c5282025c0a9,0xafca36b3846eccbcf1,0x2429bb729452d22c62,0xec3488bee97346cac2,0x311825288c7a56f217,0x8f1262584b49812409,0x2e24e6e21723446e74,0xfa37af67537af347a6,0x894deb37af64d2992d,0x18df53aaf9686e804b,0x27c669404b8347a0e,0x6f21a8f37d52a5a31c,0x95a80f20dea188fdaa,0x47812e39ebd93664ea,0xf9d23f38a3279ebdd3,0x404b83618586f52a2f,0x37d4a91b31c029864d,0xf2d39437326a5403c8,0x2783aac8da17eb5ee,0xa88dc0a6004f08bb9b,0xabcdd7b386479809e0,0xa1b324b0dcbe28eea4,0x259d058f5856357]) (by decide+kernel)
def stopd7_31:=stops 40 [0x3ac250247d84f848eb,0xa52ac21a695600212,0x61063c3ac208187584,0xeb37f0830eb094061d,0xfb0830364eb08303ec,0x27d8410f0f9082067c,0x25d84106527d841015,0xb20859b20820f30859,0x1f2104423ac2088c79,0x20fb09f041d6132104,0x4107584101b27d84a0,0x42112ec26427c3ac00,0x800875a888f64223d8,0x4d08f0eb087f65d84c,0xac27c78758458f0f91,0x912ec21269740023c3,0x1282c3ec27c5875841,0x11606c9f6]
set_option maxHeartbeats 0 in
theorem stopl7_31:stopL7 stopd7_31:=stopg7 (stoph 292 1208 [0xc5dd693a8636ee86f9,0x26e9af4bbad242c31b,0x5137a046027c2192bd,0x123485e9cd0debd968,0x972339d00a606e8b5,0xb9ebd9e7531d270495,0xf9bce014c0d5ec9ba1,0xf99cd014c23aa67145,0x31031be71cd9e6724,0x12e11320b9c09f0636,0xa1921013e13f4025c0,0x4a4af025c1bdd8dd25,0x6012402426e96361b0,0x2127e97fcbbc74c932,0x793979d89027c7b992,0xda59453d73436868c4,0x33de4773511ba013e0,0x6d794924027c73ae56,0x84bbc347812e006208,0x47f3813e2491b37029,0x5d61809f09f922025c,0x70df5973348237d3ea,0x9b46c027c472019446,0x673d7d8d939686f5ec,0x90c1c3664e50da3620,0x445ac80971ecd80d81,0x6cdd618d985af7739a,0x79d19f7167376409f0,0x7008f025c57a793661,0x9f079b151b875a520,0x804b8f7ad362a374c8,0x8ea991b46cc0a606e7,0xd928051091e0700e7d,0x12996bd46e787feb]) (by decide+kernel)
def stopd7_32:=stops 40 [0xcab08802558008b0eb,0x3eceb0943e1d610ca,0x27c4475b609f0eb09f,0x25020b3e8d242503e8,0xd8450f2ec2500a93ec,0xceba01f65d84a07da7,0x111f66ff40bb0940b2,0x84965d800940eb094,0x43ac22899721092cb9,0x1f675843472ecdfc00,0xfb3ac3643ecbb92f08,0x81b2758423f2ec0040,0x2223adb000875800,0x4336c2044956105156,0x4332e70014332e7081,0x628eb0eb1432ec05a1,0xeb1855948028e72828,0x2eb2acbae4c4ab2]
set_option maxHeartbeats 0 in
theorem stopl7_32:stopL7 stopd7_32:=stopg7 (stoph 272 1255 [0x809646d7684ec06e14,0x3c8579b89de04f1027,0x19cd789e60dc727391,0xb814c2509bd6276837,0x3713d01b9728b9fa11,0xe58d6bad7b26eccbaf,0x7ca5fa329246c4f50e,0x88a4109ee04f606f59,0x13d47bd627c0940c40,0x1b814c25813c0c27b8,0x12e0d812e04f906f19,0xc7bd7935202f75f7f8,0x66e480a606e2750025,0x606f21a37389f40da3,0x204fb1ec4f805e6c0a,0xf513f01bc7213e809f,0xdd34b13f809fa0c6dd,0xc5cfccbd84bcdeaee6,0x513f033984ff005308,0x46a280094f91bd79a,0x45031a8a0404fd0614,0x580ad0c8a06050206e,0xe5f427a0dc55e04b83,0x36614c27f0366e6cc2,0x23025c1bd78a082537,0xa04ee0688f14b0380,0x14b57a8ea28a0a0d8a,0x3789b141c09de05061,0x80a123514203b95f46,0xd028608642858af142,0x6806c06143c0a1c050,0x5088aaa4da8aca2fa8,0x13fc09e03b16133276,0x44443214401bf62830,0x1ad78a280513028901,0xa2fa828d815a0bc515,0x59322d5b14124d68ab,0x80283813f009e21f1,0x64814582b8aae6145,0x19597af2ff7579e5cc,0x1a6f1458]) (by decide+kernel)
def stopd7_33:=stops 40 [0x27e7141467ce0168cf,0x3c6fce0010667ce11f,0xf3b11773801e33e708,0x7004c67c998ff3b913,0x48cf5151fe73427e,0x7ced04fce1016e6fce,0xd0a33e70a23e7001c6,0xb60168cf4002d19e52,0x5ad19f6a613ea2e3f,0xd1233f75a27d4647f0,0xe0075a33ed04093e02,0xe9433c005f95f68511,0xf96696e00a4c33c004,0x4e202fcb71817e5385,0x41473940fd2dc005f9,0x17f30be09d0bf2f8b1,0]
set_option maxHeartbeats 0 in
theorem stopl7_33:stopL7 stopd7_33:=stopg7 (stoph 128 1303 [0x4a1d2954abd1a964de,0xb8a657976f3162ba5f,0x9c697434a8cea2aba2,0x63238735d78a3bba59,0x35d0333f36a99fc786,0xc9573515f536af2d5d,0x7f3b8cee898f938cb8,0x663c9bd33a52e955ab,0xe86f2182fe32be7cd4,0x7f573f7b8e247d032b,0xcf8fdae669e1a38b8a,0xaad3c18699031ffb29,0x9d9d1]) (by decide+kernel)
def stopd7_34:=stops 40 [0x82fcb34be00582fcee,0x97c302fcae0bf51b2f,0x17e5705fbc2f8405f,0x4e944380162889260,0x41477002c52621c00b,0xf00862578c4312bcb1,0xcf2bcb3c417e59e30a,0x947028ef0eb705f802,0x9371fca0c795f26a3f,0xe14778759e2fe4e47f,0x4014c475804032bca1,0x52bca07095e98a0a3b,0x1a1433f70028678040,0x7e1d630af284851da0,0x15e1d616e5f8758cf9,0x669e5f8834f2fc3ae1,0xeb545f875a8e95e1d]
set_option maxHeartbeats 0 in
theorem stopl7_34:stopL7 stopd7_34:=stopg7 (stoph 160 1323 [0xbd276d4ac5f279f24d,0x70cccefede8ccc5a7d,0x33c3858efca3ede805,0xbd1f142c593276f54c,0xa69e987b572637cb87,0x4f75937dccc9830f5a,0xa0c767879d23e7abe7,0x6d46eab8d2d93d2960,0xb5e866f5c6cdc98232,0x80ad50ceffc8dcb926,0x92cabfcdedbcb919dc,0x48df092aa772c419f8,0x555b8cfc2153cee6e5,0x34186f6bddca91bc92,0x9e6ff456614257c125,0x619c937d341993d0cd,0xe192ff6506637431b8,0xab8da]) (by decide+kernel)
def stopd7_35:=stops 40 [0x82ecb44417e003acaf,0x27620bf84b66579688,0xbd9140b73dc428f97f,0x1eeca11439e1140b73,0x6207b806450e764515,0x105051db08a4639c44,0xd3ac02da95e50524bd,0x5a657969aa2fc0140b,0x458a90f0049a50ee00,0xfe51f15e5160a3b401,0x5b72bca2a1477c9e8,0x4144f6779a29414778,0x41442a7793f9414779,0x4142ea778f29414779,0xc01098678009d20679,0x7387e902dc407e903d,0x9f8fe5a00a3b8b1014,0x11f984fc]
set_option maxHeartbeats 0 in
theorem stopl7_35:stopL7 stopd7_35:=stopg7 (stoph 157 1333 [0x3c0e81ee7374fa68de,0xe3c0e8060ffd08a702,0x8003707714e80a7239,0x1a3bb8bb8ca8a72053,0x30a76128adaeb514ec,0x14f06424969dd5d27a,0xf03bdf248a924a153f,0x6f12434cf1cc07d014,0x82950c02901b67a4ff,0xd17b30a780d1775c24,0x47eb9b408566817b66,0xd029f0f1b71a3714f4,0xa02880a7a059c5cc53,0xd14918a30a7c3d3519,0xb9eca11b2f6ae8dddd,0x5945a95655f9eae34b,0x54efda51e24fa965af,0x14fc1123a4aa7b5eae,0xb2acbd77150032b0bd,0x2244abdfd264aa275e,0x715964d64d00e41ac9,5]) (by decide+kernel)
def stopd7_36:=stops 40 [0xd65863caf0010730cf,0x4af007a619e00544f1,0x2619e00276219e016e,0xb0859dc21730be011,0xc0260b33b7905997a0,0xa08fe00b623af14c2e,0x31fc0269867f2984fc,0xe458efe449e58ef94,0x5d160e12bd31614768,0x54ee2ca0254f62c116,0x1a897ed02ccbd00582,0x867802cd0ef3511fda,0x48cf005941249c0166,0x21476802530cf0013a,0x9df28a3f805bb2bcb1,0xe77867cc27cb067976,0x962bc06a9867802c19,0x94]
set_option maxHeartbeats 0 in
theorem stopl7_36:stopL7 stopd7_36:=stopg7 (stoph 121 1345 [0xee7ae5936186f95519,0xa0681868fd3df268f4,0x99c60c371fa4b98305,0x70e7348ffc794ccef7,0x8fea183130c8992e64,0xc961adf4e3f1c3c353,0xd9e81a67a0660c34a9,0x9e4f1870b003916f0c,0xa64bfa89e801c8cfcc,0xb2e6f471c3165bcf29,0x61a3b923d3319c634]) (by decide+kernel)
def stopd7_37:=stops 40 [0xf4fd0fd1fcbbc3f4bf,0x7427440599ba202cc3,0x8009d0b333c4059cc3,0xa16614a56800b39867,0xaa040599faa060599d,0xe0140599de002cd61d,0x2f44113cc3756f6613,0x8af0044f30cf433227,0xc2d52bc607e95e80e5,0x97f28e20bf18b7e568,0xdf102a216e7d87e85b,0xbf2c203b4fd1016f30,0x7cc37c44a497e210d4,0x101fa6f8894b2ec417,0xe107e95eb8220bf09d,0xbe5343f4af5c10fd2f,0xa3b4b081477800fd2,0x805c32bc416a97e584,0xb2c1476]
set_option maxHeartbeats 0 in
theorem stopl7_37:stopL7 stopd7_37:=stopg7 (stoph 99 1363 [0xf3bcd67e343f00ee0d,0xbe9be9befffb2ef345,0x765199714c9e299931,0x4337169b26b2396f49,0x6c78c7f626f55d98f1,0x4c664d3764c6f8d30a,0xfe98cc9aec53334cd6,0x41ebbcccee152e6fa9,0x5dfe9a6c63e7b85c0a,6]) (by decide+kernel)
def stopd7_38:=stops 40 [0xd7a0544bb0058354ee,0x3e00704e99e0070a89,0xe53c7f003a619fa261,0xc33c004e9833cb3e2b,0xf9511fc544515e00c4,0x1de00b54af00583b4e,0x28cf0058214ee2ca05,0x2a619e13a288f2c13a,0xf2c3ca28ef15308f2c,0xf2c2879cef2c285d4e,0xf2c28d4cef2c42e28e,0x86f2a640ef2ca4228e,0xb484aa95e010dc81de,0xdc00849e3ac0262293,0xbc4244423bc4244463,0xbc00e1093ac0084883,0x97d719ea463f8848a2,0xb903bcb5e55c81de00,22]
set_option maxHeartbeats 0 in
theorem stopl7_38:stopL7 stopd7_38:=stopg7 (stoph 114 1365 [0x2faa655c54369ecf31,0x3655860e5f546e3f65,0x39e64f59e69b289fed,0x832f0700570ef48e2f,0x4f75349b78e369a27b,0xec3054dbdac068c9f7,0x48fc3300af7dc7157c,0x9eb8d89e64ec4f3162,0xe39b8fe3ab32b3267a,0xfa47e191e99bd38e8a,0x598333d1c59cf4fd42,0x11599]) (by decide+kernel)
def stopd7_39:=stops 40 [0xa3be5647f1c12028ef,0xa39db0018533c61480,0x481dc002fc81dd0080,0xa40ef804051dc007f,0x51de002e481de1725,0x2031e57b82028ef404,0xb80c440eb0025e40ee,0xef009882e49f9105c7,0x47680e440efe449e40,0xf32077100e12bd3101,0xa92b42ff7002067800,0x1da01a1033c0342077,0x1de19e5da40ef24405,0x8c2bc4a4815e0033c8,0x1881ce2064620938f1,0xbc429397e3c708af19,0xa40f784b8a57801e32,0x10789ac620f0f71039,0xc84]
set_option maxHeartbeats 0 in
theorem stopl7_39:stopL7 stopd7_39:=stopg7 (stoph 85 1381 [0xc01c835d9278e39c64,0x31a922b5666a464fe7,0x186430a9ef71fb3c98,0xa71f8e165bcd4e3a7a,0xfe80720710de466de6,0xe3ab32b30e5bcd4d0b,0x7a8672aa3c703e87b1,0xa798d4d5bb9b9370c3,0x478]) (by decide+kernel)
def stopd7_40:=stops 40 [0x4f61103bc44620f135,0x7a1c88207b8895b2fc,0x3880ed207ec20b7207,0x27650881cec8442209,0x1ee0191039c0321041,0x24e210d631ee210d48,0xc4428c412743b11188,0x991118826b0a31039,0xe0231039c0088c4127,0x7e882028ed104051d,0x71caf149205e881492,0x2f481d600e0481dc01,0xcb080a3b402e495e00,0x81de41f15e003bc81d,0x3bc005d903bc2ecbc4,0xa40ef544051df6080a,0x4051de18240b7001d,0xa6c240ef003e640ee5,0x2971de0031481de18,2]
set_option maxHeartbeats 0 in
theorem stopl7_40:stopL7 stopd7_40:=stopg7 (stoph 114 1390 [0x778e9571e31d5c7e66,0x18ee8647e5918a0bd3,0xc3ab5ec7403e8463fb,0xb2c03e823bd1cea00b,0xf473d33bc705e3f3ea,0xb2ead12257d377b45f,0x5878ef5c339f580d0b,0xc77fecf3b26e73430c,0x6f1f9302900bba99be,0x9347fc9b00af65f224,0x2b655c31c9ce3805e3,0x874923ab3470c359f2,0x1f81]) (by decide+kernel)
def stopd7_41:=stops 40 [0x95d2028ef0025640ee,0x27f2028ef202a57cef,0x1e52028ef2028854ef,0x202879cef20285d4ef,0x10172ceb2172028ef,0x9f02584af43d8028ed,0x1e3870051da00bce01,0xd14578e18a2b401799,0xb807851df0063caf1f,0x12bd3401476808188e,0x90a3b40348067c00e,0xf281845794085b97f0,0xa3b4014095e2258cb,0x5ac03b8020495e220,0x1df01f15f0160a3b40,0x9d70050ba9de3cb005,0xd15067cb28fa0070c0,0x4c228af1d11457801]
set_option maxHeartbeats 0 in
theorem stopl7_41:stopL7 stopd7_41:=stopg7 (stoph 91 1344 [0x18f7f55771c4f48ffd,0xc0ad223f158059942b,0xe6f53cd8ad80be6157,0xccabe9a5d3fd34deee,0xff266f4d9bdd5567dc,0x7b0c4fd4f77319df72,0xbb2615901680aee0d6,0xb146fa02d014577069,0x615e03b8acaa2bb836,0xc8f7f55d5dc578068a,0x1515901a2b]) (by decide+kernel)
def stopd7_42:=stops 40 [0x1e2043c9f01282bccf,0xa33c006dca33c00879,0x21e47ae688793e8250,0x6710f2f973443cbe18,0xf4410f2fa5a443cbe9,0xcc17c3843cbe10f245,0xc41aa93f2890a3b443,0xa5c678035523e53e2b,0x99f2d63fa018f2be50,0x1d630374f1d68000ce,0x37a67cb68fe00374f,0x42cee00b9e57a00,0x374c1e68068442cee4,0x684a0caf400311d698,0xda00a0caf28396f2bc,0xb88fe80384af409851,0xccaf1331fd0006867c,0x6844]
set_option maxHeartbeats 0 in
theorem stopl7_42:stopL7 stopd7_42:=stopg7 (stoph 67 1402 [0x693173c31defe465de,0xae29b3dd64d9e2bb9e,0xf260c35190e38eee36,0xd6fdc7e75373373d4d,0x821ad9abf6dd300b20,0x820643043005e06017,0x726940]) (by decide+kernel)
def stopd7_43:=stops 40 [0x23bc009995e26630af,0xa3b4006e923bc606e9,0x7699e80006799e8090,0x1725e805d12bd00679,0xea3b42e4a1751db2e6,0x5ea57a01292bc005c,0xe30374c1d65b230af4,0xb65bb20dd2fc864615,0x2d9105fa01180fd641,0xd2fc864417e31a209f,0x9333c24c36cb70930d,0x374cf2774eb2fd0000,0x36d619e432b0bf00b0,0x86c36cb740b0519a00,0xc86ca14af1a121b2bc,0x1b2bcd5c7b0b93572e,0x6cba8fe50aba657802,0x10fc36cb70b9145]
set_option maxHeartbeats 0 in
theorem stopl7_43:stopL7 stopd7_43:=stopg7 (stoph 160 631 [0x5f867e60e9425a6e64,0xac78dccdcc5d5371,0x5f80afa0de92342bf8,0xb763eb1c57f01d3041,0x58102d5aa616004730,0xcfdf98b043dc58111c,0x1bd57a737f7e6ae657,0x309ec185830edd68f3,0xa3dd160c3bd773f774,0xc0616101a3e5fd8fb9,0x51e02c2030b0a1dc27,0x7bb161032657304fa0,0x161c0bcbfbef116184,0x50635c2c3874451e06,0x1d3809f832e86e858,0xe65728b74d1051802b,0xb2985880a80723d56e,0x1628062c4831316202,0x17cab1cc2c5816240b,0x5378b1419159827995,26]) (by decide+kernel)
def stopd7_44:=stops 40 [0xf3834412f46850fcaf,0x54af005b257a00180e,0xf40f8af403851de017,0x4ac7f0cd0dd2ee5dc7,0x5805d72bd00018733d,0x7800dd4467800dd307,0x48f0031a88cf0dd145,0x864af4088519e0063,0x57805d92bc36c515e0,0xacef4028954ef19914,0x94515a0102caf40288,0xabb6578968719e3ac5,0x38cf1d61c630f1d625,0x70719d60038c91de00,0x38718a2bc02ee95e00,0xc4b4e14af12d091307,0x700122e0cf0910af2d,0x12248e70012310e]
set_option maxHeartbeats 0 in
theorem stopl7_44:stopL7 stopd7_44:=stopg7 (stoph 136 639 [0xf7f79fa2c60434b6e5,0xb18190807239262c68,0xe2c7016303858d0aa0,0x9b9e4593379b40c7fe,0xae2c7830b1e15cdaf2,0xc32ef33be455732be6,0x45900e3075013ce15f,0x911efef316401a24ae,0xb95dd5a3788b0e35c5,0x47a6269fcf6f8ae8de,0xfa6ba9fae32bb95164,0x9301fa4d9c5921eba3,0x757145930caa6562c5,0x43bfb516506b9b9993,0x14cc985940ee3f165,0x8cfcc29281658722cb,0x2cb]) (by decide+kernel)
def stopd7_45:=stops 40 [0xce0070489ce12318b7,0xa33c01c295e00244c1,0xa2bc0048a833c0048a,0x48e712d13730738488,0x9b9ce0177caf0026e,0x2d3872bc4dc515e007,0x381468cf0015e68cf1,0x785788797c27e21e5f,0x8f1a42e5e47f18f345,0xcd64c16e01784af00a,0x75e2443347d003592b,0xcd19e0391a33c06234,0xc268af4c28d1dbc893,0x67801ad2bd50d697e1,0x8ed00a891a43c03434,0xdd4af375305b92146,0x67805e32bc4a4d15e0,0x341299a33c06834]
set_option maxHeartbeats 0 in
theorem stopl7_45:stopL7 stopd7_45:=stopg7 (stoph 90 649 [0x1403906c59811fa1a5,0xb8274dde673a9b3c9b,0x323cefaabba9fb2e2c,0x72b8b341df5e6efa8b,0x580a4a0c28b32099bd,0x6a66cbfcff0af41916,0x7045745f9b762cd876,0x2cd8167045742ce816,0x519f9b8b3c2cec59c0,0x4fc2cf016780b3e029,0x5c0b28059f1e8b400d,0x62d000a5867e2cc816,0x5f97e2ab7]) (by decide+kernel)
def stopd7_46:=stops 40 [0xbd8fe00e1caf7c68af,0xd50a3467801f53467c,0xc00939a33c00c6a833,0x3fa23a2297aa051a33,0xbce57857af296e4c6,0x2bc4fc515e017a4af0,0xc294af0089257a248c,0x15e2ae5bb20af2dc2b,0xbe97d1fc264005799e,0x2bc0057ac33c2bc2d4,0x98caf00bd6578578a,0xdc01c1243c013195e3,0xc7f1889657b82428ed,0x5ab833803815733e5f,0xd00126e0cf52d1fc00,0xf8af0089657b85828c,0x4c08fe017b4af70]
set_option maxHeartbeats 0 in
theorem stopl7_46:stopL7 stopd7_46:=stopg7 (stoph 65 1429 [0xb34059801cda1bbb77,0x9e5b0c6f9685377f50,0x55cbf6b9d7e45a014d,0xa35e7afbf3655814a2,0x445a10616846f23014,0x67fb3c9a7abcee015c,0xb4203bc85a2061688,0x70b4805a402d18168c,0x39755fbcf]) (by decide+kernel)
def stopd7_47:=stops 40 [0x4af00bde57b67028cf,0x712579c4af895e00f3,0x895f32bc01c595e716,0x2bc63d715ed863caf3,0x2a60eb00bee57805f5,0xc3a7013a1d380bd005,0x3c4443a49f0e95f923,0x7ec8f0e91847800e92,0x3371bc0180d13ac3a5,0xbfa57cc18fe00e34af,0x71e78bb0033ab8cf00,0x28230f1d630394f1d6,0xb0188c1d61a630f1d6,0x29d307929002da78e,0xf0a3ac0066983c948,0x504f1d600394f1d66,0x15d3c75b600a8f2160,0x130a3f800d33c7580]
set_option maxHeartbeats 0 in
theorem stopl7_47:stopL7 stopd7_47:=stopg7 (stoph 41 1403 [0xc6f537aebc9a2cd8b4,0xac9bcddc542dff862f,0x7331b31b66cf26d62e,0x1b11596791793]) (by decide+kernel)
def stopd7_48:=stops 40 [0xa2bc02ff95e24628af,0xcc38e497a9ee378a98,0x2bc00e495b3123925e,0xc0657806012be23e,0x5f07288597c018148f,0x45c85088597c1ce216,0xb79602f53605c7ae0c,0x5d801c98c246013603,0x3163f801d88ebc4102,0x15e38384af1c9851db,0x9b024a9b00409ea99f,0x933e39c7261472801c,0x4af4c6051da99f14e3,0x5f88bb4c6051ca6038,0xe63711760313039d6a,0x4d888e22ec0624433a,0x1d3889b111c4]
set_option maxHeartbeats 0 in
theorem stopl7_48:stopL7 stopd7_48:=stopg7 (stoph 79 839 [0xb457d17753f639b4fd,0xbc45bbf2667299ca31,0x38962d30d79e2d28f1,0x5a616c38b5005a602d,0xf8716a00b4e2d8b520,0x6c5a901c9861c5a711,0x1a5816a80b5605aa1,0xee1c5ab02d508fc5a8,0x630b50153069a05ac0,0x16b45b16b42a2d40a6,0xaf02d70d7311bdb36b,0x5b016c5]) (by decide+kernel)
def stopd7_49:=stops 40 [0x5b60188eb0188344eb,0x8414ed98f1fc0625c7,0xe449e67b601c8cf009,0xfb60e12bdb261476b6,0x4af0098284efe41425,0xa5c76802db2bcb6e64,0x49ec1257870ae2bd30,0x9da98512a9dbc8515a,0x9ca9850f39da98510a,0x9ca9851159da9850f3,0xa57870cc995e985115,0x2e3f07091595e1c332,0xcccf999685fb058ff3,0x28af0f32428ed00d03,0xee08b2ed82da17e1e6,0x33c2546ccbedc89a4f,0x165db408b2ff700095,0x682d09f681]
set_option maxHeartbeats 0 in
theorem stopl7_49:stopL7 stopd7_49:=stopg7 (stoph 119 1446 [0x2e3c9bd45af02d884,0x402d9801740b6605b2,0x4406a02d98880ba05b,0x8b6a0decf8c5c616c8,0xf1adab3338b6c1c6f9,0xc2da801741bc5b716f,0x602e830b6c1f90b6e0,0x2d9801a8563e2bc467,0xdc837be4500bc05b80,0x7a5748c2dd8f45ba02,0x2bf3d7a02e870b7815,0xba01730ee02f002e0,0xde837a2de830b7fe18,0x2cc0b7c0d87efeaa2,0x767eeb30b7c05cb9e6,0x5c002df8d661660c51,0x9b42e181708338b820,0x334]) (by decide+kernel)
def stopd7_50:=stops 40 [0x403409533c7a4254be,0x45a06923ac22ce123e,0x11648eb08b173247d8,0x12a4851db33648bf00,0x85d8008b2bc22c615e,0x22eb17211670b908b3,0xbb08b105d8458c2ac,0x2e65d845a06956116f,0x11655845cce976116,0xc12b18b71812aa8ef0,0x5e14212a5f07384a97,0x2f400e1553ac25451,0xfdc1d24f888b427da6,0xe7222fee39127ce447,0x6ccbf0ff1456a278f,0x366490fdc01a19ed,0x6648ef60d1b32477ee,0x1b8724bd003]
set_option maxHeartbeats 0 in
theorem stopl7_50:stopL7 stopd7_50:=stopg7 (stoph 145 1475 [0x45530dccd5299059a5,0x618a9618d8b3c37c8b,0xc54deca91638d86371,0x97acda785f22fa9951,0x7f58b493431b816615,0x5984d5126d54d525f,0x5985659a3d5d4c8f8,0xb31c8166099bcf17ce,0x3061e3e2a0620d62c0,0x2816635367cb02cc1b,0x86402cc0e160b21e83,0xfb2e79a594c6eae136,0x792c035007ff0cc38a,0x78cacd9e8386cf40c3,0xd5843216]) (by decide+kernel)
def stopd7_51:=stops 40 [0xbb890a3b7700d4490d,0x9fdc4a67ceddc48519,0x3067ee0038cfdda0,0x4879c8b427f70a23f7,0xf400f4923bc00f4b42,0x1da01a6a2486b41c92,0x96867b42428cd68485,0x1024f8068c1e67801e,0xc0343067801cd0cf68,0x67b40a12fc0049b433,0x2793ed803433c0345c,0x23b5a0a23da0a2b5a2,0x52477894922b400e49,0x476cd18ff3423f8c0e,0x6090a3b493e2bc7121,0xa71fec121476cd28fe,0x2a2428ed001ca48ef9]
set_option maxHeartbeats 0 in
theorem stopl7_51:stopL7 stopd7_51:=stopg7 (stoph 114 1496 [0xe8f552c6e464cf5034,0x564cc02883c32a9802,0x6a80ba3d36ae82d5d5,0x45fc64f7c6700ba192,0x71097a4cb270dea062,0x896379905c7cc63c56,0x8607e42ec44a5190c1,0xf93c8c3264e180390a,0xd3f63f322a654cecd1,0x94dcba6a6a9e461b37,0x154b7fbf18051002d8,0x14e19183]) (by decide+kernel)
def stopd7_52:=stops 40 [0xda18248b7001ce48ef,0x2477b62428ed504851,0x5c76800d32477800a1,0xe4851da8890a3b490a,0x64851da8a24851da4f,0xe4851da7264851ca72,0x30895e42e4851ca42,0xc33c2049f2ed6132bc,0xa7c73ea7c578948e2b,0x57b61292bf53e29c76,0xc57894cd595f352252,0x319e18620294cf0a58,0x68c2bf405291e20296,0x78e1918e7221185791,0x4095e39044af182b65,0xbcbd5715e8223797a8,0xa30af1818247a298c2,0xd9e115e72]
set_option maxHeartbeats 0 in
theorem stopl7_52:stopL7 stopd7_52:=stopg7 (stoph 69 1508 [0x2b825a831691905fc6,0xe32266798d4c3cf220,0x55437a02b80c30e7a9,0x585efc225e91611bdf,0x9262c38b8fab48fe37,0x9b805100ef08f1a0eb,0x10181d5d03db54bf64,0x321c05]) (by decide+kernel)
def stopd7_53:=stops 40 [0x72e5f1cb8ff09854af,0x7f6178c5f9cb8fc186,0x9864bf0c32892f985c,0x28ed9ad1fd922a96ec,0x56115e18628af0c310,0xbf539105fc23992bd1,0x9b11fc01cc95f35e20,0x6e45b08af22d85f8ef,0xb845797bc22bcbde31,0xf8e5ff17c39bf8b761,0xfe2bc47e147696efe2,0xaf149fc5efe1457cd9,0x9b51fc017b95e008b4,0x229c7ae115e143f8be,0x8734af6439a5b8f5c,0x1cdc22be10e694f]
set_option maxHeartbeats 0 in
theorem stopl7_53:stopL7 stopd7_53:=stopg7 (stoph 75 1515 [0x23b4fb479b59833066,0x1787a065001781993,0x861a3eccd37764c9e6,0xd9f5dcfddd97f63eee,0xb8c2f2eeeccc66552f,0xd016817e616d9a633b,0xed8b9fe3007235176f,0x2a89f1]) (by decide+kernel)
def stopd7_54:=stops 40 [0xf2fc01cd95f09874af,0x71b08af84c4257b261,0xe3fc26232bd0e6115e,0xbf2871dd914396e50,0x4495e2211449dea762,0x840a3b40082893be11,0x9495ec8515ac8515ec,0x6508c1ce3994239d92,0x2d590a497b08be4af,0xc8c1ce0073239d96,0xf2dd907297e00be4af,0x8af18b76536e57b244,0xe7b943c62de122b95e,0xe87620874ef2dd8c1f,0x2bc44221d3be6e4417,0x8c77801043a77c221d,0x2218457910c2]
set_option maxHeartbeats 0 in
theorem stopl7_54:stopL7 stopd7_54:=stopg7 (stoph 91 1517 [0xe015802940b379a9c7,0xbdfad0c2e3fa9e6b1f,0x18ce1c77437b2fe0a1,0xea82af7d343081a306,0x7a911ca66a6937f22c,0x7c98056003909e9f8e,0xd3cd63fcd96216061c,0xef74c60ccf990d4cce,0x1cc1868eee86f5c18f,1]) (by decide+kernel)
def stopd7_55:=stops 40 [0x8af9bb8c57888c28ed,0x7428c738e8518ef8c2,0x3dc526317b0a31839c,0x2bc40b8c63dc406ac6,0x2c62dc00e8c7380221,0xe20c0a3b4708147684,0xe3841229de22106a9d,0x2bc74215b3bc412295,0x845788842e277c215b,0x99bf2f45266f4bd2df,0x8e1492f4526704bd14,0xa9de8b220bd149305e,0x2bc73128ad9de00406,0xcbf003856cef0d715b,0x6caf62515b2be70c56,0x80204fd1180c1f2005,0xc7087c7788c0b8fd11,0x9c51fc43e2b]
set_option maxHeartbeats 0 in
theorem stopl7_55:stopL7 stopd7_55:=stopg7 (stoph 100 1525 [0xa780ae084a01a821a6,0xa71d32dd247321074a,0x939371cb0c4351abfe,0xc6bc77cbb46a50b4a9,0x5c85c55b0b0d98934,0x8f97943513f7540b90,0xc553e38e193c0b909,0x931b57afd7fc69bd3f,0xcc9eaa79900b902cb3,0x1605280cd458619bd6,0x334c54cd6f285a67f7]) (by decide+kernel)
def stopd7_56:=stops 40 [0x3e00b7caf00205c4ef,0x7ccf9c745b2fc40609,0x5e9360189caf00a0a,0x804592bc00e0bd3af4,0x495e132f8af0073a57,0x15733c005e983ac031,0x3a75800bd62b3ac02a,0x4af00a055ccf0017a7,0xd6312bc031795e018b,0x8039f2bc534e7caf14,0x78a6b1a95e29ac6657,0x18e4af00c6e57be785,0xec000b533c031d95e0,0xd4cf53d1fc005aaa33,0xae33c2842d4be00a02,0x3d2bc00f7983ac005a,0x24ccf00c7e57806,0x49aa33c24c394bfb,0]
set_option maxHeartbeats 0 in
theorem stopl7_56:stopL7 stopd7_56:=stopg7 (stoph 70 1532 [0xe67005613f417e48e6,0x300006007a2ff867ca,0x28bfe039bc18011ffa,0x8aab95c60106c5d736,0xc01c877ab2c9b166e7,0x78c04060214d9f6637,0x300fe8cf180c13f72e,0x3679b02940a6931460,0x3d8c08060406]) (by decide+kernel)
def stopd7_57:=stops 40 [0x126b8cf00126a0cf,0x32bc032095e12628ad,0x960a3b406058768064,0xa3b4020995eb1f15e3,0xe55867ce48feb0c0,0x8fe00505619f3963f8,0xa1585e800e75867ce6,0x1a6b0cf00142b0cf3,0x828854ed5828954ed0,0x8288aced582879ced5,0x78016f0d53b94fc7e5,0xe595a1aa28af0d57c5,0x3872cedd03965e86b8,0xe35b3b435cd6cad00,0x27e73c7f1b90d723c0,0x1c67801b91c67e8251,0x4cf0038944cf1b959d,0x5bdf15f3a23894]
set_option maxHeartbeats 0 in
theorem stopl7_57:stopL7 stopd7_57:=stopg7 (stoph 97 1541 [0x12202a85a3247e02e8,0x848fdc188052802946,0x8621802b1e26588052,0x9844c2b2676b9e74c6,0x4c570b107f479b0501,0x218d4f4d5c327ae363,0x1546cbe83a37770c47,0xc9a488bc5dd5fefed,0xc8622b8aca3282c039,0xc374cb0f0bf1f86328,0xc1]) (by decide+kernel)
def stopd7_58:=stops 40 [0xc00778809dc3967caf,0xf8af1017c579a18e2b,0xbd5411f43bc515e1de,0xc1d60099701dac8b80,0x409fb81174ad0180,0x2779afe00813bcbef,0xc0f8af1c22e5780c01,0xe98fe22e3780c0b8ef,0x13e3a754af2657c57c,0x8e33c44400e33c4474,0x719e1d21024f888a98,0xae478748c993a003a4,0x13b43a57ec719e1d21,0xf8af3371c57801930d,0x68ba56b2384093e1a2,0x9d71c5797d8c997a32,0xd60070b69d6326f8af,0xe30f8eb1c6051]
set_option maxHeartbeats 0 in
theorem stopl7_58:stopL7 stopd7_58:=stopg7 (stoph 90 1549 [0xb2ffb8072105a61e3f,0x135c87773655d1bfb9,0x861203090349fb9bed,0x2803b61f8613060f9c,0x30a0c64a8c283d778c,0x95f46151ee22378716,0x76c6150f998881aa22,0x7215c61602d5c3e421,0x185c0b8fab8c2c0580,0x366c3c7e3090185c0b,0x7e2c38b318617030b0,0x1b0e6ca54c39318604]) (by decide+kernel)
def stopd7_59:=stops 40 [0xae9d6a1f15e38304b7,0x94ccf6c03419e0070,0x78e14b8ef6cf8af6da,0x7c57801c34675be5c5,0x5fa19248f5431c57a2,0xb2f48bf412999fa1f1,0x45e03419e43e3fe828,0xe2fe821f27f41ae93a,0x1c5167692990595e43,0x22f7c57801c6ba7680,0x9084099e3a764204ef,0x49f00242102679af8,0xbe2bc70a0813bc87c2,0x3bd03c6f1c81e57890,0xfe578e2032bc73e117,0xdf19395ea8af8af7c9,0xf8af7c22e57cedbe2b,0x13ba]
set_option maxHeartbeats 0 in
theorem stopl7_59:stopL7 stopd7_59:=stopg7 (stoph 104 1561 [0x7d753691ff2052857,0x50f91fa260b3698a86,0xe1b0c48faba4db80a,0xb7c0c1c574574165fa,0x84c3686ddf6c1910a9,0xc955706442a18ae052,0xa2138a81721de3f16f,0xf4b53bfbe4bd0dddc1,0x16efc9223601c8168e,0xb77f72fa7b77a5e939,0x205c7e38584cd9bc38,0x13171f9d2f254bd032]) (by decide+kernel)
def stopd7_60:=stops 40 [0x31bc80df15efa77caf,0x6192ccf0074660cf20,0xbc5b4515e00e8c8f00,0x25794e9814768b88a2,0xa60cf45f0060cf313c,0x334bb0cd3028ed005f,0xbf48f0cd3a52ec22c,0x578064d2bc334515a0,0x2568af90995e2be74e,0x4e5791685d9761768c,0x5e25785dcf197e5e27,0x4265785d97c976426,0x785d8a2b4bc593caf0,0x568afb2995e2beca25,0x8fd60004299e5c28c2,0x33d51c7f00caa57cf2,0xae578728a2bc0072a2,0x46228af00c]
set_option maxHeartbeats 0 in
theorem stopl7_60:stopL7 stopd7_60:=stopg7 (stoph 94 1558 [0x1b0f2e0d1016ef1f8b,0x8c34088aa1e959777a,0xa9fbfaea6cfacd364d,0x4cd4cd98dfe98d10bb,0xb4cc6d794dacbd332b,0x77979d65e4ff37d332,0x2601cbeeaee17794bf,0x1898145469a3814a06,0x189c2bb3c9bef97777,0x5993bcc0650e46271e,0x15e3f3]) (by decide+kernel)
def stopd7_61:=stops 40 [0x30628af9e91de79c7d,0x19ed950a33c504515e,0x65e873b2c97c002155,0x446787384297c8c66d,0x44e4b70e71457800e7,0xd1391457804532bc30,0x99ed8009399e1da28a,0x91e0140d299e014042,0x86091ed940a33c0060,0xe86093e182cb64f919,0x597cb750182cbe7bb2,0x596cb79eb0c12dc30,0x7b4304b765d0c12dc3,0xa2be7c47d0c19ef2de,0x15194ad1f314578d28,0xe8ce8ca568828a2b44,0x4bd0a14692f8574515,0xa13012f8bfce8]
set_option maxHeartbeats 0 in
theorem stopl7_61:stopL7 stopd7_61:=stopg7 (stoph 80 1576 [0xad9f6c9beb202b8e79,0xe27108c0650778312c,0x18ea6c96746851bd8f,0x533062399d75cde67c,0x14ce98ceb2665df533,0xdcdf5971a6f2adbd45,0xe7b2e3780d41955c4f,0x4b9ecbb2]) (by decide+kernel)
def stopd7_62:=stops 40 [0xc0050a233c284214be,0xa4af16314578508a2b,0x314bb1613012bc5851,0x8a28ad3613012bd524,0xc34c515e0034d119e1,0xc0042ae33c0060a233,0x7784286096e8852e33,0x3f0a22b5c778a2555c,0x803952bc4ac515f3e6,0xb8a2be7d47d0851457,0xc9fc954af9f91457cf,0x28af9fd1457cfd8a2b,0x512152be804515f3fe,0x2be80c515ea6a28ab4,0xe28af5331457d028a,0xfa0914579c98f395f4,0x8a2be834515f41628a,0x507]
set_option maxHeartbeats 0 in
theorem stopl7_62:stopL7 stopd7_62:=stopg7 (stoph 122 1578 [0x7a32e416bc1884c5cf,0x7fa6f7080401941dea,0x5d7e5cd2718bb138d7,0x1556ee6268aca6ab16,0xcc75165cb6a34ca983,0x63c3725883d1bc68c4,0x2b875ffedbcdf4b1c8,0x2aea7eaaecdd9f6de0,0xce6f45cda7ea79bd43,0xa6faaba39067aafa9f,0x5cafa863395e84ef32,0xbb915f7dfd5]) (by decide+kernel)
def stopd7_63:=stops 3 [0x57a9b8a2bc85c8acaf,0xa1114]
set_option maxHeartbeats 0 in
theorem stopl7_63:stopL7 stopd7_63:=stopg7 (stoph 4 1583 [0x2391bd4]) (by decide+kernel)
def stop_d_7:=((((((stopd7_0 ++ stopd7_1) ++ (stopd7_2 ++ stopd7_3)) ++ ((stopd7_4 ++ stopd7_5) ++ (stopd7_6 ++ stopd7_7))) ++ (((stopd7_8 ++ stopd7_9) ++ (stopd7_10 ++ stopd7_11)) ++ ((stopd7_12 ++ stopd7_13) ++ (stopd7_14 ++ stopd7_15)))) ++ ((((stopd7_16 ++ stopd7_17) ++ (stopd7_18 ++ stopd7_19)) ++ ((stopd7_20 ++ stopd7_21) ++ (stopd7_22 ++ stopd7_23))) ++ (((stopd7_24 ++ stopd7_25) ++ (stopd7_26 ++ stopd7_27)) ++ ((stopd7_28 ++ stopd7_29) ++ (stopd7_30 ++ stopd7_31))))) ++ (((((stopd7_32 ++ stopd7_33) ++ (stopd7_34 ++ stopd7_35)) ++ ((stopd7_36 ++ stopd7_37) ++ (stopd7_38 ++ stopd7_39))) ++ (((stopd7_40 ++ stopd7_41) ++ (stopd7_42 ++ stopd7_43)) ++ ((stopd7_44 ++ stopd7_45) ++ (stopd7_46 ++ stopd7_47)))) ++ ((((stopd7_48 ++ stopd7_49) ++ (stopd7_50 ++ stopd7_51)) ++ ((stopd7_52 ++ stopd7_53) ++ (stopd7_54 ++ stopd7_55))) ++ (((stopd7_56 ++ stopd7_57) ++ (stopd7_58 ++ stopd7_59)) ++ ((stopd7_60 ++ stopd7_61) ++ (stopd7_62 ++ stopd7_63))))))
theorem stop_l_7:stopL7 stop_d_7:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_0 stopl7_1) (LevelN_append stopl7_2 stopl7_3)) (LevelN_append (LevelN_append stopl7_4 stopl7_5) (LevelN_append stopl7_6 stopl7_7))) (LevelN_append (LevelN_append (LevelN_append stopl7_8 stopl7_9) (LevelN_append stopl7_10 stopl7_11)) (LevelN_append (LevelN_append stopl7_12 stopl7_13) (LevelN_append stopl7_14 stopl7_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_16 stopl7_17) (LevelN_append stopl7_18 stopl7_19)) (LevelN_append (LevelN_append stopl7_20 stopl7_21) (LevelN_append stopl7_22 stopl7_23))) (LevelN_append (LevelN_append (LevelN_append stopl7_24 stopl7_25) (LevelN_append stopl7_26 stopl7_27)) (LevelN_append (LevelN_append stopl7_28 stopl7_29) (LevelN_append stopl7_30 stopl7_31))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_32 stopl7_33) (LevelN_append stopl7_34 stopl7_35)) (LevelN_append (LevelN_append stopl7_36 stopl7_37) (LevelN_append stopl7_38 stopl7_39))) (LevelN_append (LevelN_append (LevelN_append stopl7_40 stopl7_41) (LevelN_append stopl7_42 stopl7_43)) (LevelN_append (LevelN_append stopl7_44 stopl7_45) (LevelN_append stopl7_46 stopl7_47)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_48 stopl7_49) (LevelN_append stopl7_50 stopl7_51)) (LevelN_append (LevelN_append stopl7_52 stopl7_53) (LevelN_append stopl7_54 stopl7_55))) (LevelN_append (LevelN_append (LevelN_append stopl7_56 stopl7_57) (LevelN_append stopl7_58 stopl7_59)) (LevelN_append (LevelN_append stopl7_60 stopl7_61) (LevelN_append stopl7_62 stopl7_63))))))
def stop_x_7:=toC16 stop_d_7
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_7:2523=stop_d_7.length:=by decide+kernel
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 491 491 2523 0x7ffffffff 0x800000000 (ofL [0x800000001,0x200000000400,0x80000000100000,0x40000000,0x10000000020,0x4000000008000,0x2000000,0x800000001,0x200000000400,0x80000000100000,0x40000000,0x10000000020,0x4000000008000,0x2000000,0x800000001,0x200000000400,0x100000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nl:=2523) (nx:=stop_x_7) hs stop_cfg stop_l_7 stop_n_7 rfl h
def stopd8_0:=stops 40 [0xb8768c4970edf170bf,0x5a2265fec1132fc024,0x5fa4a132fc44fc17e1,0x4cf17691984bfa1548,0x7f1c2265d8898c2bc4,0xc44e864afa171fd52c,0xb61132fd9847fa1b1f,0x68fe0044caf113445f,0x72bc60a395ea9e3faa,0x23f9468f651a3f8014,0xf8046b2bc623595eaa,0x4860f7d9e0bf0add85,0xfd8d890ff482065fec,0x225f947a42ff624547,0xfec045f80d890ef485,0x20d85]
set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 245 491 [0xac4d2ac84587b3687e,0x59371ea8a2c5c69854,0x4b27563c21164f2f18,0x7b5ec5aa2f1dbf6a15,0x38be55155176abce79,0xfd9b550f5b55d6a155,0x753b26a1978d98a73e,0x6da87bfd6a8b9682e1,0xb96a9b65c1d6dac2ee,0xf845db4e699d50cba8,0xa4b09bc548860e73d,0xc1774470586db2aa4b,0x2a117a85caeb14de10,0xd3bad3c5522148f48a,0x55f610c1774438e0b0,0xf9542a44a7c94ece99,0x6efa891757d934174c,0x4b2d5682bdabada0af,0x58d152a2fb2a05df1a,0xe445a606ce2d973d99,0xa4ad153beb7961e464,0xf20654f634854aa576,0x154295a5d]) (by decide+kernel)
def stopd8_1:=stops 40 [0xd848b7d910b7d8e0bf,0xd8f0bfd820bfd830af,0xc40c7fd860b71db0b7,0xf6282ff62a2fec6c2f,0x51e3fec28f2ff62e2f,0x1b0afa1d1ff614897e,0x654af4171fe87c7f0,0x5faa1952fec0ca97e3,0xca95e32ab8bf5032a,0xbf494465fa4a212fc0,0x307bf811b2fc2b446c,0xa63f804823677a411b,0x6caf11b245bd128fea,0x88dbc2fc408d97e304,0x46caf1c2365b]
set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 204 523 [0x953a0ec1a785c2995d,0x2eef552915753b349e,0xf68d75207e552950fc,0x35ca63f0bd3672a6b4,0x953c92a0bd3d7672ab,0x1c76c819e4f85d5da4,0x44efe0952b50b161a4,0x2cca7b88b154b8bfc2,0xcf0b9e2e3e4e565e30,0x8e5cff69dc8e845eb1,0xcf417f3e3becffd717,0x5dcb2d0b087e1879ac,0x12cf4c4f8567860470,0x6925aa6f1b461879b2,0xf70c839f2d567f7e40,0x6f0b5a28f5af6a9fe9,0x412a22d54f6a183858,0x4d5f45a094aa7fa995,0x5a88e0b0f93532094,0xc3220b42c31e498bf9,0x41ab51]) (by decide+kernel)
def stopd8_2:=stops 40 [0x3074caf3671fe89c7f,0x6578e9ae2fc74cc17e,0xa3121de15be0bf003a,0x2b54243fd215e97e15,0x18b485f8568c5a43fc,0xad0090cf0ad0090ef,0xc2b4f17e15a66290ef,0x209f0ad245f856c42f,0x856982fc2b4717e15a,0xad0047d148fe57a3f,0x6198cbfa2d1fe8ac7f,0x77a43632fccfd217e,0x93c19e012783bc624f,0xf82fccfc7f41e0bf00,0x2fcd8fc17e6d23f9b4,0x3c402fcb782fc178]
set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 186 550 [0xf4cf771ba7fa3a176b,0xb56be930aad5447039,0x33526455f4624af22e,0x44cf3626652b3a5d2c,0xc218cfe3c4c3332161,0xb0f8b160a4cdc6442,0xcb36a8aefe1caf9989,0x55f434cfcca86a861f,0xbaae6361d1215736e1,0x3b5d7d710e8af2c5f7,0xa8a38588e162ba9417,0xdaaf3af3cd8755d76a,0x67fbd373db17366a4e,0xece635560435848999,0xbcfa790d1c89322179,0x4f68b1e1f267a3a8ee,0x3c54c7c9d190af7e8e,0x8ce2f922e2853]) (by decide+kernel)
def stopd8_3:=stops 40 [0x19e0aff048bf89e0bf,0x1de0bff0f09f11e09f,0xf0b8bf6de0bff060bf,0x4c547d01e08f01e0af,0xde0921e3ec0047a43b,0xec90bf7490bf043121,0xaa3f800490ef49d0bf,0x43bd24c2fc275217ea,0xc02480779e18fe00b2,0x8487fa01890efa2f1f,0xd000487786da42fd00,0x91c1de15e90bf4191f,0xd2183c7d8048e0ef18,0x43b448d217c9151e3e,0x37242fc3cd217c3222]
set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 202 576 [0x6969ab2d35134340d5,0xecfa1e2477da63e95a,0x83848a24083e4bff3f,0x9982d70afc22412441,0xf0502ef92c78989193,0x315b2b2a9bcfdd990c,0x3b18bded29ec44bcae,0xa56cf0cd755b7cec3b,0x8d8f1083cdde6449d8,0xc96f590319c3c5b240,0xa3b112f61b3d891793,0x313c1838448d2ce686,0xb9fa6f376c44bcefcc,0x870bd20a394a1f3a7f,0x3a336f3846c78e5cc2,0x9b9024eea7ec38cfef,0x9476cf5724bdc82753,0xbb04d8f1c8333d3e8f,0xd5556fa0e54f76f7ce,0x1a7b3d50]) (by decide+kernel)
def stopd8_4:=stops 40 [0xc1de90294af6890bf,0x6245477d81890ef189,0xbe189171dea06243bc,0x9171fe92317e18690,0x1fc7dd217e4ce90be1,0x4bfd090bfc090bd557,0x3690bf003921de9020,0x7e94ea4307ea0d8fe8,0xd4bf0cd485e866a430,0xa446d2fcea5217e907,0xa5f804860ef187485f,0xc05da43f50547f4882,0xdd8485c27e85da42f6,0x4877950a42fec24547,0x2a42fec0afa43bec00,0x42fc52d217a6ca3f9b,0xa0a]
set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 217 491 [0x3344da7562c9a9e87e,0xd5679cd33356defc9e,0x4b202580684ae31eac,0x5425a0efa19adeb3e8,0x9707825b01d38b983,0x7bf17d412e8f499b5f,0xc061210083c2b60978,0xb38a1300f061178097,0x2101dfa1ba36424301,0x8c46b84bc10584480,0x32bdba13080f09107b,0xaafbb2ae84c43df9d6,0x6307f864dd56defbb3,0x861320a79ef8b9f42,0x87b343e7db04ca33dd,0x310f62d39a27b53099,0x2808c84421114c3e21,0x77d2840414baf77e12,0x5ab6f55161338973f9,0xffe97fe878c2671cfa,0x44a1338e79c2681e31,0x1669821319e135009a,0x551da09a00be73d50f,0x2a865db0a4ecca1018,0x9ac3acab6f4e953aa1,0x39665f49ec2f213600]) (by decide+kernel)
def stopd8_5:=stops 40 [0xf8daa8487f8048a8ef,0xda8fe36aa0bf1b5485,0x1ee24e90bf514625f8,0x84877b65090f750917,0x97e20a90bd55d1fc02,0x1d717ed80243bd20ae,0x717e38e3f8e3a42fc7,0xa42f828522e3f9995,0x2a45c7f8b1a45c7f05,0x16148b8ef0d3485f86,0x1fc0245c77a444b8f7,0xc68d217e25690be55f,0x1d97c90515e012223b,0xe0411e7d021bb2f811,0xe604765f000411e770,0x8fe0023d81dcc06ecb,0x811e5dab0]
set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 213 532 [0x4da35e123852ea82c5,0x25fe82571609b84ae8,0xf65d67faff41378f1c,0xbc04da0509c03a10ed,0xc1150087c042c22109,0xf2b609c40be8f670f9,0x7101091879dfd8bac3,0x9c83aa151a287864c2,0x667f6e9a1398616b90,0x2873d85a27165b67bb,0x13a0096c30b412c027,0x3a8cf74d0c3cb0b59e,0xee84ee2cc84ec1df21,0x4b81d84b209db3fcc,0x13c80f36742780ef3f,0xb3fcd0c2750e84e43c,0x4ec0309cc67bacf22e,0x701e373d9f99709e40,0x565c2780109d067f82,0x91c1b9e10c08b3dbc5,0xf05827b1e8f2613d00,0x27c0109ec7ab056b09,0x61c112808742a1feb8,0x1290261e1240b7846,0xe0e84fc3c13e87427a,0x140009f407f04fe027,0x502398a14089427f0,0x1006be50a0c7b90a08,0x286014280a]) (by decide+kernel)
def stopd8_6:=stops 40 [0x43bca0dd97e32e50bf,0x32e40bf3c51fc00479,0xfc0047903bc80dd97e,0xc7f5631fe8d47fa331,0xf545c65d982e32ee8d,0xf4723fab28fe00b8ca,0xe8ec7f5671fc033395,0xd1f8fe008ecafa3d1f,0x2e5f8cbd2195f4823f,0xec0cb93e32e60bf1c3,0xb89f5032e4f8cbaa27,0x7fa451fc00cb95e32e,0x303765f8e1bb2fe91c,0x91fd40dd93ea86ec9f,0x15ac7f003823cef56]
set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 136 644 [0xa7652bf9f735eca4be,0xba5fe7c9e4af65392c,0xe6e150bec864a5f369,0x3ce5d92daeb4c6ee7e,0xc303c3e8a638b83072,0xf0654562d8dfe35ea5,0xf5bcd4a973c0c3730f,0xb68e01c80f67308113,0x3a61d9e66fac177376,0x783e2bb676d1450eee,0x7d757fc0faeed6cbe5,0x74c0cfc4c7cdd28ae8,0x129eb48]) (by decide+kernel)
def stopd8_7:=stops 40 [0xb1fe9247f0011e60ef,0x9447fa4f1fe9347fa4,0xc1702ec6dc6fa531fe,0xec702ef8182ec7702e,0xbd9a47f36d1ff82a2e,0xef8402ecb702ec0702,0x9b6f02ef8382ed0702,0x49774abc0bbe0ade5d,0x2edb702ed4702ef833,0x2fc0702af8222ef82e,0x46c0be0a3045f05182,0x3f851b82fd005197e1,0x851aa2fec05197eae2,0x717e146a0b70a3505f,0x28d]
set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 179 657 [0x370a6d25db03a738ab,0xd3c2ee450fb2173a2f,0xe2de6e122e6509da43,0x44e351292d0ca58b81,0xd4e52d4d69b6151ead,0x9170badd6d4d61532a,0x4c6ce405c019cd6dd6,0x154e939d69f4d5310c,0x75a534e154eadcce6c,0xcb758558ab73394dcb,0xd421f9658559a4975b,0x7025083d29c3e8d59a,0x58781e02e07c56aa32,0x403204ba10860e2b54,0x4019025a9f63353a53,0x953a8649535d3c8ee3,0xebfbe5a69ad4a9ad29,0xc9ad2b0f87f1]) (by decide+kernel)
def stopd8_8:=stops 40 [0x3f8519b797e14688b7,0xf4ae3f851ab997e6de,0xe9647f5751fc005195,0x8be008de57a37a22d,0x92b8e2fc95d817c4ae,0xba227e96c7f257305f,0x12fd007897f4ba3f92,0x1e300bf2c1e25f820f,0x98fe6e61e25fd2f8fe,0x789b895e1e2aee5f9b,0x97e1e260bf1c1e25f8,0xf15c5fb60f127db078,0x3b4007895e1e2889f0,0xeea417e1a417a02e48,0xd20fc000a41df23a17,0x6905e020]
set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 213 698 [0x21937a9aa91db207ed,0xe1079bccefe0c64e76,0xb7b830de1c2c4e28f0,0x4b8607f21f4531c5c1,0xce1d5c3054f1bfc835,0xf839f09a6d7587d736,0x23e4e609bec9e60a40,0xd0bb5b39a617c86a19,0x1a174533f9e81767d1,0x7cd0eefb8f87448616,0xd6c4d367fc1f3ccfa0,0xecff2f0431cea8ae07,0xd59eefddba749a15bb,0xeda5a73c7e769ea376,0x78c8ec62f567880640,0x6f0d7766a59f6cd365,0xe32135239d217cda10,0x6cddeff8f15b643338,0x4c6b952334db1f9547,0x4e345da92cfdb6c9e]) (by decide+kernel)
def stopd8_9:=stops 40 [0x3b813a907f0e0520fa,0xb8fe0523a1fc0af48,0x2182e3f80029077029,0x20ef9130bf012181dd,0x6dc82fc0409077802d,0x3f857c82fd00090778,0xbe404097f82417a402,0xcd905eabc8fe007483,0x7f0120c1df211b4bf0,0x7b4c63f85dc82f6984,0x4ca3f8a0c82fc52e41,0x120ef105905eabe8ff,0x2fc8347f20d5c5fb60,0x5c778b0c85c77869c8,0xe2ec3dc6fa671fc048,0x237185791b9]
set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 262 729 [0x6c9ed19c29586c91bf,0xe98cb0399e58403207,0x56b6ef8b332dac2e72,0xf18cf5eda7dfbbc56,0x3e99e260633711610b,0x2e2080b8198b6d33d1,0x91aeed08a5e9a22f2,0x396f351dc94ae70891,0x4eda59a8ef08b99314,0xdce110653395b1260,0x6c0ad2d793a49d053d,0x12a0496c2eb7b23ba5,0x23645a6716895b4f22,0xea167e2164a2017050,0x5d4f76a45ea7bf0bda,0x422cf713c3558baeda,0xd2ea17a17736401705,0xab1654759a65ed85e6,0x2ca24f3ed494e173ac,0xf299d756870b1611a8,0xaafca1f74d274636ab,0xd32a464850f93b918e,0x933c8bacff642929d5,0x6ab16567b72e58674c,0x780ba0d430b34833c,0xf8d132284588264969,0xd0edd658d898cec244,0x67]) (by decide+kernel)
def stopd8_10:=stops 40 [0x8dcafa691fd5fc7f,0x614995f4d63fac08fe,0x47f0052657949a22fc,0xf008e2578c4712be9b,0x16e20f10b70020f70e,0x7105f8838c2bc41c9,0x2dc708396e20ef0bf1,0xdb08396eb063f88398,0xd388ff4de3f883ae2d,0x2a32bd0747f0020e57,0xdecd770bf00546578c,0xcd63fa0f8fe005eee1,0x65f8c17b2bc5ec916e,0x70bd96e2f6f0bf102f,0xc7f002f657b617b2dc,0x7a]
set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 169 764 [0x5456cc43398b417e6e,0x628d5effd737d3ddb8,0xc4b39f7feb725d25d3,0xd5663ce22fcaf9c81,0xd3aad39b4e21a0fd6,0x6621ae757c18b9bcf1,0xef97d77d64751d4f73,0x54b8b643ee6d69559a,0x896991c8c2ca678912,0x2fc6b387e93d6f0bab,0x5d6c8b89a9d0c744d4,0x2fcac5d4178bb5b451,0x27e6553d662e3d1a38,0x9fa5b2e451357ce45,0x2fe7268b05cb87d115,0x4f3954c8e191c9a16]) (by decide+kernel)
def stopd8_11:=stops 40 [0x3067caf1cd1dc7ac77,0x4f9819e2fc00cf95e,0xfd398fe60660bf3031,0x8ff4f23fd3b8ff4ea3,0xe209a49f184d257d3d,0xd257934982fc9a5e13,0xefb570bf0970bb004,0x1532f805c207780297,0x4af6970bf095b85f5c,0x1970ef1970c1df7029,0x47f1f1b85f5cfc5f28,0xfe0075c3bf45c2fd61,0xb860ef187b85fac38,0xeb123fd3f8ff4fa3f8,0x2a047f00a2e1d]
set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 98 780 [0xc3913c4f4c6c9e7696,0xdd57f6dcbe8644b133,0xae77376bebe61d1fb,0x922691d4e7c2da6f37,0xd0d5f43648ea0c6473,0xb22a721fa6c5954d0f,0x94161858b9ce112e49,0x248991710c57cdd415,0x2ba386792557e6]) (by decide+kernel)
def stopd8_12:=stops 40 [0xb163f8b1dc2faa0c7f,0x15e02e223bc216e17c,0x210c0fb043181d7705,0x5d8209f2fc00260758,0x5e86285f82b45f8208,0xc10c287794ac5e8628,0x3a17fd8a17e084143f,0x7160478fa0008a1de5,0x11f4581083f8b02187,0x802c08ee0530be1c58,0xd6205e86205e86205f,0x17e084103fc10c2077,0xe000881de43a17fd88,0x6d2f8704117cb1a40b,0x83103f811e207d026,0x41881f8]
set_option maxHeartbeats 0 in
theorem stopl8_12:stopL8 stopd8_12:=stopg8 (stoph 290 790 [0x678710b927a535d379,0x930fb7bb70992a1fe8,0xf7730f39be36d36dec,0x6eaa4d9cb016c04d44,0x86bf515294c786c641,0x5d676a63e95bd05d44,0xaf477be8f1fb9d64b5,0x732052fd47513ce9e4,0xcd39f142b2253df9cf,0x39b33c509270bcd285,0x2652cd13bcefad4e06,0x6453beafd43fccb1be,0x165f0fe32489dafd4d,0xc8c17df61a5fe644b5,0xcf34db2a17c741ce72,0x33a45d4b699a9662da,0xe0a58ecda6d9afeff2,0x85f0f12c6513db39a0,0xe89a69e4765f4efba3,0x97ab4f2729e4ab477b,0x31d2b3c031074d8c2f,0x936f0597df38148230,0xbf909b9e5fe51df17f,0x40ca85f42ce73c8c64,0x9e42fa5aea4be379d7,0xa4bb7ad753e47692ec,0x89f255]) (by decide+kernel)
def stopd8_13:=stops 40 [0x3f810c207702ac40fc,0x440fa0441e1fc08410,0xbb103f815e20770e0,0x7d800440ee0443a1fc,0x434a2f434a2fc14a3c,0x11e3e9d4a2fe5562f,0x7200448fe409811fc8,0x61fc801083f9002187,0x20ec5f201c08fa4009,0x477021992f9002447f,0x91045f821652fd0000,0x45e86345f823c68fb0,0x47f3a345fd6345e863,0x45f02165347f023ab3,0x208be0910468fea853,0xa08d1dc26e08d1fc12,0x478d1f425]
set_option maxHeartbeats 0 in
theorem stopl8_13:stopL8 stopd8_13:=stopg8 (stoph 257 862 [0x3107503585f34bd1d,0x297fc947b85f44ee0a,0x5f1617f5b7a5dd4d43,0xf17f53673f11932b7a,0xc9584be6fb2fab151d,0x6539cfc2c5ef69e5e5,0x2d7f4cd48ab2c09e24,0x5766bbeefbbc66f7fc,0xc4a91dafd2d4e6ccfa,0x27d6e5016c3aad3d25,0xe310de64e96ab4016c,0xb40d7505666da858a,0x8d0d0198474175b348,0x52c9ae98f85fa6e3a8,0xd44fec5650b9a3a93,0xa28665a1c2c0eb9cdf,0xfc9b0bb16a4b2116a9,0xd47dfb07ce2abeb450,0x7bfdfbb74b05f53cec,0x7456405c0ec5766a37,0x6b9b6c9cc5eac7317a,0x4c72929a628a13450a,0x614575c16db3ef150d,0x292947286c19565333,0x1054ac]) (by decide+kernel)
def stopd8_14:=stops 40 [0x3f8106347e020c68fe,0x868fe0558d1f80ab1a,0x891a3f9302347f028,0x7f021868ee05a8d1fc,0x8d1f40961a3f810834,0x17a347f027468fe1c0,0xd17dd8d17c0af1a3b8,0x488d1fca011a3f88d4,0xbb295045d800468ee0,0xc78f90418f1f608344,0x8f123ec1563c7c820,0x7d821078fb0430f1d6,0xe1cf2edd1e2ec11e78,0x760bb1e3ec15e3c759,0x88d4bb047ba1f7d8f1,0x5823c88fb6c08f1f67,0x1061473ec0023c7]
set_option maxHeartbeats 0 in
theorem stopl8_14:stopL8 stopd8_14:=stopg8 (stoph 343 907 [0x846915d9aea3159dbe,0x23761c980e483a1c8,0x3911df7c143951e0e5,0xe603b3439701cb074,0xe4425839a06d821cc8,0x761c880e6c3315d930,0xe482b0e743ac87380d,0x6db0e80073e039e160,0xaca77dfe0e88074202,0x1d200e4c63f3387462,0x2aec1d38f074c03a50,0x68cf3661d40351e334,0x520d12309aeb32e5e4,0xe605a3339a342287,0xf83ac0c875619c21d5,0x50075a11ca2be6474e,0xbe0ea8583c9a1cc80e,0x7481d76ae82b65bf4,0xe0ac9978a17ade0eac,0xccd6cf1ae875e35c3a,0x1d800e941bc39d09af,0xb2843b112875e03ac0,0xe61d55c96db6b0ec86,0x6a8bc6a876625db8c5,0x543b41aa65b29f756d,0x5b6c1db80ed8076a05,0x1dd00ee44a1dc0e4f2,0x96272659daa8b9718a,0x662d0ef037c3bb01f9,0xf16671877c03bd1a87,0xe61e5878203c00cc3b,0x696666a87e62d85995,0xe180f0853983bd1adb,0x183be1cd3cbb5b1e1,0x61c725e58feb9eb0f1,0xea1c3b612d7fac3dbe,0x5583eaad7e6f9ceead,0x2878a25dadd59c67d,0x3c712ea1e5878c03c2,0xb101e7cd7309b87900,0x80564b917ec3876403,0x80ee04b876e0313107,0xc3ca01e200f0c6a1e4,0x2f30f2c2bdfb5a29b,0xb0f38079a03cc]) (by decide+kernel)
def stopd8_15:=stops 40 [0xda5fd2045fd20418ff,0x423a5f820d90ef043,0xac5e82a85f820d50ff,0xe083123f53020c7e86,0xc7e821818ed043031d,0x831f60832c3f41080,0x18af0de8bf7418bf1c,0x88ff0dd0bfec18bfbc,0xe9062fc0020c77820c,0xbc305397e3da3fd21f,0xe2fa18bf11d1fc3642,0x2f62062f6a0fe1aa17,0x2bc36a2f43122f5306,0x2f44062f46062b4606,0x6785e84c86]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_15:stopL8 stopd8_15:=stopg8 (stoph 558 975 [0xda88d5a2b2f6ea4755,0x15da92f70a75da7fa1,0x380c802ea7b1a7a59d,0x1e90aa974f48b55df3,0x5257592fd8ab28ecd2,0xb40d748cadfebc894a,0x8cd771feb6c2d12a80,0xfb7c82c0660b0852a5,0x73aa23e8d019847278,0xdfbb75152ab5a98fa2,0x2e0fc76ea3b04cd3d,0x4d7f2c13b6a7347ec6,0xba9e44f4c76d52792a,0x45db8093c92c05b08a,0xe11aad547ccd669f6a,0x9455ef6bb4476c2264,0x5529efcd5698955246,0x2d1202d035d494d49e,0x66680cc23a458f4b7c,0x57536ab61b49019823,0x488854c5cc3a923ae9,0xb24eba1633b23d1d34,0x93626e56cbe849c533,0xf6d976485e504ecbd5,0x4c676d267a73f1d922,0x2f282765f564cedf5d,0xd1527341d9273f29a4,0x9e74e93befedf9d6e5,0x77cf08b4ab5bf3b16b,0x589db7da8563599362,0xc335d462ab6f833c76,0x84a09db226a4ea7158,0xce6b34b554d8a91c24,0x52755ec76d59a8e58a,0x24e48adb94b845b25b,0xeaa8b8d8f887892157,0x9d83f630d354a4b512,0x862fea76417d569d4d,0x995a4aa1563f06adae,0xd6946a5469dcbf7e94,0x59136d72f15434dca3,0x2a935e0b9d37ebc7c5,0xb6a92ae3b628d36e7a,0xdd46adbeb7a1a3752d,0x354edbdcd525bacfc0,0x56c8efa871578fba77,0xd989d4e7aafbf6869e,0x8a577f6a3561a5adc6,0x269eb55b277ddf53c9,0xf39b53ddfbbd51d0dd,0xabe351b6fb6a63ccf7,0x355bdf9b6a73c66c51,0x9cc2c46c9534eda768,0x63c2bc84d2a9dfb7a8,0xbd16d0fd8ed77dfba9,0xaefd1d4b5a94e51a68,0xf77eedd456dea7a9f]) (by decide+kernel)
def stopd8_16:=stops 40 [0x6c18bf5018bf0cb0bd,0x18af0c88bf0cb8bf,0xed20418fd041851cf9,0x3f4106c876820c3da7,0x31f2083543f410611d,0xad0de8bd7418bd1c08,0xfd0dd0bdec18bdbc18,0x872f40020c76820c88,0xbd0c3da5ed20c5e86a,0x308e97a1b215a1829c,0xbd0d5125e8be862f4,0x8bd6c18bd5018bd0d5,0x8bf0018ad0c88bd0cb,0xab123f4110797e26a0,0xf821158fd0432b1da0,0x3aac5]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_16:stopL8 stopd8_16:=stopg8 (stoph 577 1082 [0x293f7bfd0a9d4effad,0xe929db8fda151b23e4,0x9a2abccf6db7ea5dd0,0x513676f9a0edbe693e,0x26cad6ca6619a92edf,0xfe8b450ad8b8e9dbea,0x2d02a46e96ea5eebdd,0xf9923c48c85dc91604,0xdf95b3ab6bf4dfb89d,0xb4f4a66ea245553547,0x3f6d26a8aa3fae8b6a,0x27a2a9e4a92d479491,0x6629602d8ce4aba9f2,0xb9b1b49e9168cc2a4f,0x80b8081a245908d40a,0x20958c95f225957d8a,0x785a27180b40d75311,0x11dc6496e38f417112,0x42a1758d53406611ff,0x913f0d2522aa033038,0x1223743e46ad4acf55,0xf4eb41564aa54f82f6,0x7e1325684bd212a59a,0x33f26b6faea554a8cf,0x39b47564ac22454919,0xf3bdfd679d444180d0,0x2444edbeaa2466bd64,0x77df963ad96ac7669b,0xad2577eedd417de65e,0xa224552ed61a6c9113,0x7b7aa6cd45666a5b25,0xc048d2f2651eae6d45,0xc656667e2474642c05,0x3080d3c8ad82b3a9df,0x148abbdf4ea952a660,0xfb7a89f27bf44694f8,0xe86e934f00c215c05d,0x5b8a753ddfbbd40610,0xed62a6ee9c6aefd29f,0xedea2530892a86a954,0xfba8a6d7965a570977,0xa2b7f5e0f1fbeda77d,0x7505fb6b4ea35f0a17,0xedd457015bda8d77e9,0x64977f2aefa7adf77e,0xb757ed5ef7e8044842,0x224667e1c255955abc,0xc57ea4ae8112121e30,0x728d74567e4f7db5ee,0x36775daeffefa653dd,0xefab73ebbf35da4bf5,0xaba37f8a44449f5364,0x563eae8c11acff8a77,0x7569e2aeffaca457fc,0x890e923216b25797ca,0x6353a1763999d9f85,0x19a9d9d1580c81005b,0x2f8322917a661f27b,0xef931c7cc8c05a06ba,0x6a1a9d1d46afa9a5a8,0x88fe5a01701acfbfe7,0xb32301681aea334f2a,0x58c5eaeb006416971d,0x119e2]) (by decide+kernel)
def stopd8_17:=stops 40 [0x558efadd0bfbd58af,0x4d41563f4170ac7c80,0x1107d63f412cad63b4,0xd17aeab17a381563e4,0xa17bdab17b7ab15b5b,0x800558ed055911fb5b,0xd65c5eb6ac5ea8ac5e,0x42a65f00ac56d6445e,0x7a5facb8fe18e08bb0,0xff6885f821910ef043,0x3023cc0028877c4e85,0x1fc105897e0b117639,0x4734c5fa60578ef0b1,0x45fa6e85fa605d0ff,0x1079923f80260477f2,0x104a923f8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_17:stopL8 stopd8_17:=stopg8 (stoph 365 1200 [0xb82d5f7539ebd52f6,0x12ec00be3c25a875d8,0x9ac259035dc3556b66,0x7823a0b866b980b81d,0xb60acc7a3e699a6689,0xe55ad12f8189897a04,0xb6df12fc728b54b0,0x6c09660c9a744c1026,0x4c4c30ac4b40261001,0xcfbfe7689883d8cd4f,0x5784c508fe0a01701a,0x5d12e422b4cc4b8064,0xbe131863b664602d03,0x8404b416944c70ca53,0xa7f329563098a1589,0xe0e625f8b09923c264,0x6affb9db97130c3a02,0x76e8a25c8f3b01701b,0xd644c606984c0002e0,0xb7fed09961d132859,0xc41df98f42608e602e,0x98e153a644cc11c4,0xbc899a005c02648132,0x7c05c0ef90fbb01701,0x5c0cacf4bfd730ff0,0x2678d432899c08ca74,0xba134405d13403b4ec,0x99d561ba6a7555c7c8,0x5a2951c4ce1e57aba1,0x1e0158f09a039899e0,0xc18d4a352b35bc4d20,0x4d61613543a26a0134,0xfb956a45522752dbac,0x6a254e89b004d716db,0x63569e26c8134c18b5,0xa26e0136c747426d0f,0xc5ab511a5169d67f7d,0xc31f474e13744b93d8,0x2ee89c01d27137c09b,0x7c75016409a80c4ab7,0x74b016409c21d13682,0xe9db62718f5b13882b,0xf77189b623ec26a830,0x7db139478de13903b4,0x83613983b709ae2cee,0x9ce2c62268c2a442,0xee9389cc04e411f13a,0x13a42b2228c1af0429,0xb82226c0e626b067e7,0x9e2c4eb02750138009,0x16a89da3ccf2844ec0,0x78f789dc3db380c81d,0x5aa27]) (by decide+kernel)
def stopd8_18:=stops 40 [0x23fea2c917e08254be,0x1f25f87c922fc107c9,0x47f820ff2fc3e47f04,0xd0117ed01123ff7022,0x7f82bc48ef043091de,0x39922ffb122fc17624,0x22fc9742fc112e87fa,0x226f2f8002247791a9,0xcf2fd66c7f044b65d8,0xbf5742fc702d479820,0x431bc112195e0016a3,0xeb042061de08294af2,0xc2bc13a18778e0430,0xbc10cf4778b78c2bdd,0xf618578c1cf2bc67a2,0x280430ef1846a57]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_18:stopL8 stopd8_18:=stopg8 (stoph 413 953 [0x3f10aa00c83def56c1,0x44f00259846e88540,0x79027f6113c42b0190,0x6a80c81d16a80c80c2,0xb13a032033380c81d1,0x279812d0230fc82b2c,0x309ea28fa13d07b1ea,0x2d8333fbc064027b0,0xaed84b408dd5500640,0x113e000c8290a13dc2,0x403613e4785cd4853a,0xbb8cdefc2d513ec09f,0xc4fd0613f07a1cb67e,0x5faef8c277013b42a2,0x980d859abe27f0a7b6,0xe2c4e6cc2a3c42b01f,0x8a04050111f140009f,0x798544f00ec5030e93,0x8816e9a5963344f702,0x14b6fc27a0d405b027,0xeb8f76cfebfe896a0b,0x54587e81db6684f501,0x9f83c6c6edbdbb4f5f,0x9b3fb72fa193db34e8,0x5d079fcb0ffd141013,0x8307b03dd85f85050f,0xb3f7aeb3f0fd43a280,0xb3c3cffdb669d14181,0x696e8a0433fb76cd5,0x89e403e161c7d94507,0x2b1e9713e409ec2339,0x5b02a528a9b38a0600,0x80a1222ce2840561e2,0x50b14e176d54d6f142,0x5d9db4dc50c04c9db4,0x42d017450d16db0b9,0x88030a1e258fa78a1c,0x60142c795b9dbb6fc2,0x85c13c51102868e628,0xc6687e69e2890143c0,0x2775507ee03d908cd3,0x9b4e1f98a281be2898,0x85e119a66f737c26,0x83451604c5150df10c,0x518028a8572ba6628b,0x3203f801e51195568c,0x28982f379b35e4f50a,0x5b8461fc80fd82b6ea,0xb076ccbcd146413d42,0xdf7539b5e5fec4c828,0xf40bf15628d8146832,0xe0f5cdf4f2fd39a687,0xbe9edf75a6a1b1e628,0x28f888a3c03f147439,0x148408622dab14801a,0x385220ad9]) (by decide+kernel)
def stopd8_19:=stops 40 [0xf820c3107f021888ef,0xf17c0847e3f8108fc7,0x1080df3fea34417e0b,0xc7f041be5f880df2fc,0xfec8117ec81083fc37,0x107d821108ef042231,0xee8417e09d083fc702,0xd17e0847a3fc5bc417,0xe0af083bc40e797e23,0xd17e082f4bb000841d,0x7c0855cbfa8f1fc265,0x37e08bfa911fc10f89,0xf0bf74f0bf1c09e1f6,0xfc10f7976082d4bef4,0x24c117e2fe3f8217f2,0xe9617e09d2c3fc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_19:stopL8 stopd8_19:=stopg8 (stoph 425 1315 [0xb40d7503e3caada4d,0x7fd09a647e176466a8,0x51aa149380be2db3f5,0xa4b6955a6805f1ef78,0x531850d427225c08f5,0xf0b32a02d034c02f81,0x8f9bd6d5016800be0d,0x5a11dd1405f006604,0x49852ab650ae656334,0x2f8033024c802d0e6,0x602774c02f8b762f2a,0x5f0cbcb42ab8dc806,0xa3a6cc403301825be8,0xd4e052a2fd0fc8647e,0xcc2e03504b2527fd26,0x152745a193e47429f8,0x8b11a864a7571ccedd,0xc8ac7ec284ac921772,0xe15258e85736ac7090,0x12d20a8a25130e38ea,0x11968a753cccf15913,0xfd32d8a6949a771ca,0x44fc0621eb193f4c7e,0xc28bb97006205e54bd,0xae17f7aea76faef350,0xd32794ba8e7496aa33,0xbea1bc85fac77b3d4d,0x9210bf00b405cf9a2d,0x2dba588f900b4197ae,0x8e93d548cbc58b98e3,0x83867cfc1604885654,0x18d6fbb5466a5b45d6,0x51d99fad015c17a4bb,0xcee46a8d4b43e0b8d7,0x5b4462bc17585466bc,0xae29c53790393745b,0xfd3f5380ae0305f178,0xd3e493aa556f82ced2,0xbacfd69ba35f52da98,0xac84a355ead1406606,0x25d11ba96566adf5a0,0x5ca7a692df63056439,0xc7cc2ff5d259294969,0x355b6663a91e44ac8e,0x7c434b6648ad4d162a,0x232f8d3]) (by decide+kernel)
def stopd8_20:=stops 40 [0xef057961deb073cbf,0xde7d0e041aa7d0004b,0x702747982c05d8e041,0xf1d63821763817a3cc,0x2e87d8e05d8fb1c0a,0x3b4023ec706b823ac7,0xf003811d63810409f6,0x3a2bc10ef97e08b94b,0x3a3bdd742ffb3a2fef,0xd16e3be3f9728fe001,0x963e8e58fe01d15ed9,0x9288be3722f8dc8fe3,0xd15e090a4bf002de57,0xd1dfeba17fdbd17f7b,0x47f4291fea4c7f000b,0x2a5]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_20:stopL8 stopd8_20:=stopg8 (stoph 375 1385 [0xbf8d88b1ecca167d3e,0x9bad9f80330663c994,0xbc1489122f1e13596a,0x97d3e554cd03a4475c,0x568535753595c86268,0x9ab25a2805612a53eb,0x25ab9152d31564c7a4,0xab22635faa4a82ae2b,0x4a30a3a0fcdcca969c,0xa662a516d5e1c98ac,0xf2bd07e6cbe6342297,0xb2f851d4bec3ea82d7,0x73679ac3eb5f2caf5a,0x62327661d9e66f59b8,0x1e507e74e55f35d6d1,0xa7329feaacbc0c275,0x53669228a8b1a42297,0xe8dd722d8ac56448e3,0x6d2ef1d940e1af2c95,0xdc7e01904b46155de6,0x6b0174c82cc2a73e9,0x8bd5872f2d931f4328,0x4f2fcedb3f5e60bcd8,0x2f1797eb5351b3f459,0xfd58bd5a3a035814de,0x2c72fabe751d78b3d2,0xe5c5190ea5de85cbea,0x85e58697fb39cbf489,0x871016c189aa2fe8fa,0x26ce28d706858f922e,0x40e5dc0a2f67d1097f,0x3d45ebb778705dd5e6,0x1dbbd64779d3f5da58,0x2c0f9f3b393dcf6159,0x5d71e217d944f0f97,0x3facb86ec7d17a01ac,0x57e96d9d5a9be22ffb,0x151df17f5343f6a685,0x65c5f8be699b3a2fab,0x861522f4c0d533621d,0xb4b60dd4304]) (by decide+kernel)
def stopd8_21:=stops 40 [0x1e8aff4b8b76de8b7,0xbea5c7f25d1f49747f,0x5e4477f6bc57801cf2,0xa9d2bea6c7fa991fc1,0xec57f65c4fa8ec4ff6,0x53e3f9bc8fa6f23f80,0x23f9bb822fc112c97f,0x2e3fa8e84f9bb8fe4b,0x94c8ee5323f94b8fa5,0x1392f8011a95e5ce3b,0xfe24e08bb041da5f82,0x21052fc0280477a158,0xc52fc10b197cb223f8,0x2a847f041a65d820]
set_option maxHeartbeats 0 in
theorem stopl8_21:stopL8 stopd8_21:=stopg8 (stoph 261 1422 [0x797e5c3097d5b328b6,0xb2b82485fa6cabf0ba,0x60d217b914551777b1,0x30c0c3fce8d93ef523,0x6c5b239d5cfce44f8f,0xe90525b48fbaec0b01,0x4aec21cdf582e707cc,0xbed80b001fda9b2c5b,0xdea3b676e9694abb73,0x7017c4615e0aaee6ed,0xde18f11b7402d035d2,0xdc680d60b124142845,0x382e749e4aaf195f59,0x4f5db79276ef6daab7,0x564f3bf6564f27b9bb,0x11c2c3c0ff27b28bab,0x6a0ca0742cb808b019,0x7ba9d16ad5976753d9,0x8fe17b5f5d40fc2374,0x60a387ed3e151cf3c9,0x2fbede16a84d545720,0xeb1383320da7ebb54,0x3f2960a962ba174199,0xa2c3eacd496285574d,0x4d567dd2bd42cb6153,0x171aafd9628]) (by decide+kernel)
def stopd8_22:=stops 40 [0x410a88fe0425688fe,0x22fc10c497e08214be,0xb445f8219b447fd51a,0x4778cd8fe0866cbf19,0xbc1662bc10a2bc0024,0x5a57d528feb463fe61,0xc01d695ea0eb4bf187,0x8c29b2bd6947faa71f,0xd95e536f0bf105365f,0x7e4da30afaa91fc014,0x9b4afaab1fc9b441,0x608095ecde3fd568fe,0x4af101785f881012fc,0xf2e91857d578fe0040,0x5d257d588fe5d220b,0]
set_option maxHeartbeats 0 in
theorem stopl8_22:stopL8 stopd8_22:=stopg8 (stoph 297 1191 [0x7863e8c0806b0ea1a1,0x59089da386806b1ef,0x452314c4ca08daaa46,0x516886308b280d7718,0x58763e2d1801ac3a2d,0xa035874d67b6bcbc03,0x65846b889cab55962b,0xde0358d9285951a9a2,0x20a68fd31c34035867,0x64a35d2701ac6c9429,0xb443db250b4815c7f,0x4459c4ad0965531690,0xc444dd0b4c03aae169,0xd32341dd845a802d38,0x9552854ae52d749eba,0xa3091354a9c147cd1a,0x53f0284013a407897,0x100b0205790c8d0ad6,0xc0b1c058c02c484f16,0xdc8a35c4dd279ae164,0x97c16113346fd2835c,0x7a0284813a82b13340,0x442d484f16340b0405,0x5a05ac01c5ab02d50c,0x5cddca976b97a7668b,0x404eb026900eadd2e9,0x40056c02a7814480a1,0x16b80bf370b616940b,0xab3116b80b0fcc566d,0x62fa766bc5af11086,0x405713151400c405b0,0x1a7154c178a5e9f80c,0xec845af02ee2f8d786,0xeccb30ac862985b105,0xc1645b21ef2e1f395d,0xa764bedf0b99087e85,0xcc547ecfd3f45b306,0xb602f397c5b512c5b4,0xb71ee5f0c2cfa5f145,0xb6a2db016e05317145,0xe5e21f99364566d0c5,0x322dc8f70]) (by decide+kernel)
def stopd8_23:=stops 40 [0x80a94beab51feacc7f,0x85f802a52bc615295e,0x88c917e44698bf2238,0x5c8ff56e3f911ea2fc,0xa7345f55e8ff5763fd,0x245f953c42feafc7f2,0x57ad38fe54e30af2a7,0x8607f1618c0ee0054e,0x7c00b303b984c2f8b0,0x81fc318103b870581,0x3020773020f0fe10c,0xee40c091fc813303f8,0x303f9008607f2018c0,0xc0664be40c111fc816,0x1dc122c0be400181dc,0x86068fe18c0d]
set_option maxHeartbeats 0 in
theorem stopl8_23:stopL8 stopd8_23:=stopg8 (stoph 146 1466 [0x5c802c80cda8a14159,0x80b610c9e016c5b430,0xaee6e77db5b4323821,0x6f31525fb66c15c172,0x2dacb310c0fcd39ba3,0xbc79a067357152d652,0x29b25f57e4702ca7bc,0xa0bce5f49682b3d795,0x5388a5ff797097cbe2,0xfa5e7dc05912ea28e2,0x570a30abba2a736532,0xc4c4f76ce454953ae9,0xaef8ca5a9ae11c2]) (by decide+kernel)
def stopd8_24:=stops 40 [0x3bc0303477286068fe,0xfc9817f89817602230,0x48ef68c0bf009981d,0x80d4c0ef0cf605f806,0x778818c0ef0a56057,0xb525fd60882fd40c6,0x88fcc0fe0c310c0fe1,0x1de221303bc446607f,0xb181de17ac0bb00218,0xb00a181dec03b4bf00,0x223bc315817e2bac0b,0x17410817cc0515e018,0x82840fe185081dc108,0x7e00a103b8a10787f0,0x1925f840c92ec20649,0xbca2d597e48e50bf9c,0x64943]
set_option maxHeartbeats 0 in
theorem stopl8_24:stopL8 stopd8_24:=stopg8 (stoph 253 1490 [0x9ab8bac0de1c22ec04,0x7983cc58bb005d904f,0x7b0bb435972b790f3b,0xe00e2ed0176c730f38,0xc0a1e62c5dd054ac2e,0x61778261bcc2ee800a,0xc87177c079ea1e5265,0xbc023e28be6c9857fe,0x145e102a376cba2f38,0x32ac5e2138e8b3c46,0xbc603182f083a46178,0xdf0e118228bc409f38,0xc1145b45e3005e0d59,0x5545e4038c93080561,0x149b228b61760045d7,0x455dd0705b807551c1,0x7aee9dee688d92124,0xc05db02ec817543e66,0xbca25b22f20178c0bb,0xbd005e712c5e61108,0x40bd805eb02f5017a4,0xf40a62f3866084817b,0xc0848a79e08484fcc2,0xb40bca22104240bd23,0x897ecc2f7004245317,0xd4c28be0035f4ec2f7,0x96bf8be405f106a797,0xbea05f402f980d793,0x5c5f80617dc6a617d8,0xda2fd017e4182e272f,0x5f002fd034b8bf625,0xc98beaf97617e40be6,0x7dc0be2030d38be82b,0xfe0b78bf60c0c08971,0x30bfa35e62]) (by decide+kernel)
def stopd8_25:=stops 40 [0xf2fca2d697e509f4bf,0xc27cbb0813e5d8409,0xefb413e5fce09f2fc5,0x1e11feb0c7f005027c,0x8027cbfac51fc9f47f,0xe5f8c09f2bdc04f97e,0x4f95e13ea8bfb013,0xe142fc25a2fe7042fc,0xbf0820a1fe106143bc,0x10a1de503ecbfa050,0x850fb0968bb9c10bb0,0x104143ec20c2875843,0x7d84f850eb0851e1f6,0x43ac2140fb3ec25028,0xc20c217658217c0021,0x21c2fc21e2e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_25:stopL8 stopd8_25:=stopg8 (stoph 409 1530 [0x2a2ff817f827f2ec86,0xfe04e5d860015e4c53,0x8186010182583d145,0x30300017fc1397618,0xb546060618140c0806,0xc60712d5f4c4e5eb8,0x46bcc60812d531397e,0xb40b18180c0402606b,0x7518240c1006070606,0xb06aeb1770755758b5,0x15f73eba10d5cbe9b9,0xf597d96a8b372a8c14,0x1610c5ca2fe5412c0c,0x9460b11182818987d1,0x618380c1a02c8c1805,0xbfc021af18400c1e03,0x8c61100760e65dbd8,0x30a00e7fd8c260612,0x1800790ade01000615,0x30b8af18584b18440c,0xd002000c32118c303c,0x86c6a61848325fce30,0x183400c405fe030e01,0x86406bcc30b8963098,0x4c818044bce09f01,0x13c00c4030781409e,0xdeafd461b01ffb185c,0x8c281902b44b5fa9a,0x3080f712f18084e152,0xf01874738c3406150,0x210618804b187c4423,0x62403000188c0c4406,0x71196bf8c4c062506c,0xfe0c1af18a40c50062,0x80c57f96076018a80b,0x7818b80c5a062c0315,0xc0c64063103180f631,0x6010017f18d014218c,0x44a3158187c13180c4,0x8e00c6e0c31b0af18d,0x62005e4c863a031c81,0x18916a618ec578c580,0x62104c06202ff818f0,0x818e057cb18d80c5a0,0xbc9fb18000c7c0c31e,0x84082317018883244a,0xe3178189007d46040b,0x814267e4bcfec63d15,0xb18941bd409e0bf9b1,0x3908c6360062018c07,0x2d7eabf9a5d78c7606,0xf37023188189833d9,0x62803138af8978c0c,0x8af36a31d018cc0c64,0x31e320897ec640031f,0x19100c86064201afd4,0xc8e064603228d6db6b,0xcf58c9229d19b19200,0xc960debc64a12c0800,0x64d12d18100064c028,0x94000f203193c0c9c0,0x652032881]) (by decide+kernel)
def stopd8_26:=stops 40 [0xd3042fc20bb97e707f,0xc2082fc20c2bc2122f,0x4585f84785f84c842f,0x4f85784545dd8085d8,0x103ecbfa03f84a05f8,0x84445fb6085f86c8fe,0x96085d16085d800857,0x84385d84705da0085d,0xb97610784bb5b1085d,0x2ac2122ed3042ec20b,0xd84c842ec2082ec20c,0xd84f85584585d84785,0x3ecbb37f085d84a05,0x1b042ec206c9761]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_26:stopL8 stopd8_26:=stopg8 (stoph 638 794 [0xa6a83ad15efface99a,0xd0ca8065302f50d39d,0xbea1ab47868c6550ba,0x4f2e32b88f4632b016,0xdbdf688ca6258cb00d,0x1465911afe727353cb,0xa70fd196c0b69632d0,0x5d0ccbc31e1cc65c06,0xf464d03238197837c6,0x6103300897b232f837,0x31f16466ecd38cc406,0x8f466311e615980c40,0xc6660e8cca06640325,0xabc6691119a00cce09,0x9387a3240018823ad6,0x616b5a197c5a32b81,0x6c02ee19ac0cd40062,0xabe58cda0db31f6146,0x749e9cdc780c405aba,0x86d57533e8acebeaea,0x6215fce337819b847,0xce00ccc519500c9e0,0xc3300e467202ee19c4,0x751aed5e33a008ce60,0x330819545b519d8046,0x2f94677033801466a0,0xc67106c66b12e5c337,0x9f2a509bd72d9cfc4b,0xdc66214e3280463258,0x28dd0359fd6bc59f28,0x3ec33c01681a70799f,0xae6da64c3288afd45e,0xe35f68b32ec2b83697,0xe1910e6119e40bbad2,0x324819100bca064105,0xb42232c097370c6520,0x1466c033d0af19700c,0xc0ce80bc57706e3390,0x88a2e6c67c033d819d,0xfe067e033e80ca33c8,0x682111a044b1a000c,0x1a180d0a06841c8d06,0x34501a240d10068701,0xf1a340d180c3458942,0x8d20068f01e468e16a,0x34985fc6921ac69102,0x258bcc06800a8677c2,0x96150d446950bf8d28,0xa034c81a600d2e2bc6,0x9e034e81a700d36069,0x101a840d40069f08c6,0x75a1a940d4806a3035,0x6a9035401a9c0d4c1,0x6ac01af8f1aac0d54,0xc57eb50d6b1ab80d5a,0xc6b2035884635801ab,0xb515f50d0d6806b306,0xc81ae00d6e258d6c06,0x47aff11a7c0d740c35,0x2be5986bd035e01aec,0x9d7f9636001afc0d7c,0x6c3035001b080d821,0x20bc31e0362830d88,0x578468f03458179c0d,0xd6206a1036381b18,0x1b2c0d942236481b2,0x31f03670b186cd0366,0x6262f401a0800c40,0xd3006d015750d9e069,0x1b4c27e36901b44478,0xd613dd446d5036a027,0x35181a8823ad6abc6,0xc36b81b200d6e06b2,0x606da036c81b600d9e,0x36e83636e01b5c0db,0x41af1b800dbe23c6de,0xd382b5a1b3c1ac2d5d,0x2aea4761d0dc223cd8,0x8bd206831ed1d78dc4,0xd9e0d5750d9206a40c,0xe6037283637201b8c0,0xa2b5aafe71b9c47846,0x8186e9037401b8c0d4,0xbd406841ac237581ba,0x446b8035301bb0578,0x900db806d8036181af,0xe06ee12c6ed037401b,0xbc86bf637881bc00dd,0x7ac0d0a2508de617f1,0xec06f508c698037a01,0xd7206b3035401a9c0d,0xa1b284e9436201af40,0xdb437b81ba40db2281,0x578df0274a9f289e5c,0x6f7037c81bb86b40d,0x7e030d96391bec0df4,0x37f81be40dfc06fd03,0x1869c1ac59b6835e,0xdb44f2e81a1bdc1b1c,0x7b00d0c25cfaf1c044,0xdde26da1b303235481,0xd638181c080dee0d8,0xa06abcde32c6760382,0x503636d01b340d5425,0x36378088e0a0702037,0x2bc70611d57f]) (by decide+kernel)
def stopd8_27:=stops 40 [0x850cbb0010ab0888bb,0xc6141433aed0a19773,0xca0a1bc3ec4141433e,0xee30a4039c0141433a,0x8e3f802900e7105201,0x23a95e5d63d9758ff5,0x877ceb45f804752bc6,0x51e1bf3841437e70c2,0xf9c00a1de49250bf9c,0x5fce5af2877ce0050c,0xf9c98bf9c78bf9c106,0xfc9247f9c209f9c48b,0x7f9c008fac91fe70e2,0xd2fd9c47b6711feb2c,0xa5a37c614b4779442,0x2969e1be2]
set_option maxHeartbeats 0 in
theorem stopl8_27:stopL8 stopd8_27:=stopg8 (stoph 300 1671 [0x130df406f108cebfcb,0xfd96b77a0a18047071,0x3468af8935434508c2,0x35a01ab80d5606910,0xb038401b140d8006ba,0x21437581b940dc006d,0xe0606ff037d81c242,0x15714707038301c14,0xc304421c70b115470a,0x6500310278d9af2f1,0xa7f8c70a04d51c3418,0xf19301b07b2f642297,0x1c2c6b97c45cb86bcb,0xa61c38178470c00158,0xc23878f7f3a2ca7ecd,0xc480e22223880085da,0x7b110e38900da38801,0x339321cf8e26193780,0x98e1435f317a230230,0xca4282303c08c0745c,0x790bc92a47d11b46a7,0x9867010a608b5f2c52,0xbe5dc880a232822e38,0xd81c4c0230223858d7,0x4c130e2801181ab203,0x547150157173ecde21,0xff47170afa8b2e38b0,0x8e3225ebc431c60583,0x38071b038d0345ccf6,0x8e3c071d19f9a5cb8e,0x390017c60c71f11976,0xf4c38b8d7460e1873a,0x39088abea1727e2ab6,0x67c176bafac38e442c,0x38f81c7044718038b0,0xe3c50b951c880e461c,0xfc68ba3f5c3aeb85c4,0xa96bccdba5ed5a727e,0xd174271807b06c76cb,0x4bdf807b0601ec3a4e,0xc76]) (by decide+kernel)
def stopd8_28:=stops 40 [0x2fc014b467802968ef,0xa2feb347f42d1fd05a,0xa2bed122fcb5a2fdb5,0xa2fed3c27c45a27c65,0xf1fc05a23c05a2bc75,0x1de52617e13a50bf0b,0x5861439c2fc770058a,0x5f002c50e72c20a1ee,0x586143b82fc7e2c17e,0x7b1628f0fe2c20a1fc,0xc3f8b04e943f8b1444,0xd0c47f0058a1dc58a4,0x43bc2e4a17e806143b,0xf282765f9678fe8001,0x83bc414707f8c28e0e,0xa3]
set_option maxHeartbeats 0 in
theorem stopl8_28:stopL8 stopd8_28:=stopg8 (stoph 241 1586 [0x89801ec0056123ecde,0xff6604600e2603ec23,0x22386000ac21d25456,0x1c9000f635052000f6,0xf1c983bafdcf8e4a39,0xa40e50098e4e0c2bb9,0x2268e58072b039501c,0xb00f61d01ec3b680f6,0xe4a221f0e5c072d11f,0xd888e4c0239281c980,0xe5807291875645403,0xa2c3980f7239701cbc,0x3938f0e622574df0cf,0x640728033f0af562ba,0x8e520d1cc00cfe398e,0x787331cc732039880,0x68e680736039a81cd,0x61e093347370614735,0x39d01ce43a39c06473,0xe7c073d039e0e473b0,0xa040e820740039f888,0x9f81a0844183039f01,0xc18015c33303060c3,0x406871ef88e8006830,0x74306ca39c81a200e8,0x4039d01a2403060d74,0x2073b0345019044474,0x108a61d140306298e8,0x7d7474403a18347421,0x1a2c731d1c1874601e,0x6346097d4fd78e8c19,0x7250c8d1a399835e6e,0x2023a40e7f6508e8e0,0xe12abcfb9e3a50f0e9,0x1e391d202b479fcc68,0x1a400e9633c7490c8d,0xa4adfec74a0ac31c5,0x263a6064691]) (by decide+kernel)
def stopd8_29:=stops 40 [0x6f65f88f942feb3c7f,0x6fa50bf0010650ef28,0x1fe30a1e3bc674a17e,0x8063f802878ef1050f,0x11297fc8a17e531176,0x85fa028fe013143bca,0xbc0142477b4285fee2,0x3c3bc40c2877940a52,0xc28a8efb030a1de30a,0x8fe1d620bf0eb285f8,0x5067cff10b665f875,0x882816e7f8828f0fd1,0x463dd9142dd908287b,0x91050fd1108a1de20a,0xc00828778828a8ff09,0xa1de502f4bb5b51f,0x132]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_29:stopL8 stopd8_29:=stopg8 (stoph 360 1602 [0x131d341923c5aa0960,0x7a7652bf5f57cb1c54,0xd385bc716062f16143,0x4024bd6bc74f0ca4b1,0xfa7574d7da64f2fb1d,0x84463a8866280c43d2,0xf3f61875e65f2cc38b,0xd481bc71805e8acb97,0xa6f7f85d9c6bb11f61,0x71904c6bb12ed1d4c6,0xe360c35f019640ea80,0xc57b38beaf9761c680,0x8ea606c0032d0a71af,0x6a5fcc755038e033b,0x1a9bdfe963ab0771d5,0xe54072b0360814757,0x78186c2032d8af1d60,0x81d641bdf2ec38e81c,0xcb8075903ac036a3ab,0x39601c7c3b8b1b140,0x26871b1c0cbc2bc75a,0xf070d90065f03ad833,0xd38d9219af363ab209,0x37397e30b2330031bc,0x3246e2d230cc215d59,0x903ae0357cb2638680,0x5f03af001b80eba00c,0x32462d43ae0b191b87,0x3a8803247a3a583130,0xd3f1d804780dc075b0,0x6e08ed70ec2006e08,0x6e03b181d8801920,0xb03a038d9f1d940ec8,0x80eb80d9e3b381d984,0x91b3c0b9e6771c51b3,0x8963ae8f4c28ed005d,0x4076906171c805a331,0x91ef30da606661a8ed,0x6d4033381dac137476,0x1db878c3b681db018,0x2ff960e50746d50334,0x3d04f801480c9f8ede,0x546d6033481d980ebc,0x8323b8004f81bce2ee,0x6d7029876f03b581da,0x884b140621ae3b8864,0xdcd91db00b8cd4151d,0xdb6066c011d8c01480,0x223b68d79f82e04f80,0xbe23ec3b8004f80142,0x6f89768ee419f0498d,0xb7b23700147731e263,0x34c0ee60bc77201]) (by decide+kernel)
def stopd8_30:=stops 40 [0x47877a178fe85e50bf,0xa3c3bca2c787e8a69,0xa8ff24d285f1698fe0,0xf4142fc01458779458,0x11fc00e2877940812f,0xfb000a1de17650bfad,0x83285b8a5942feb4c7,0xa1deb6e3f8028a8ef1,0xe00a223beb547f6c00,0x84c2fc274817e50515,0xf72c3081ce00b103bc,0x403b80162073961040,0x2d00ee2c2201fc586,0xe92e3fd6c8ff5ae3f8,0x677841cc2fcb08f97,0x15b63f802c1]
set_option maxHeartbeats 0 in
theorem stopl8_30:stopL8 stopd8_30:=stopg8 (stoph 256 1598 [0x6e21ce29bd6f134f7e,0xcc8dc63d8ee20d6f64,0xcfd1f6f646e51ce29b,0xec06e6161dd40ee80c,0x9ff28ee805d701880e,0x8eea077703380679,0xb033903036839ea3bb,0x703bc006d00bba5c6e,0x908d767b1b326a3c77,0x99155fadbd5fed1ca3,0xd7f72f31e8dc72d0c,0x7609477903970f6391,0xaf27d467303bd034a0,0x6daf2f36467406e6cf,0x9d84bab233a8f6557d,0x3bd86467702f51451,0xc8e0c051df0332c777,0x88b3af8588ef807260,0xa1073b80560707033c,0xfc0efc077d1ec75263,0x30f04078105e3c001d,0x83e117a0398a040698,0x84019e822122f664d4,0x4301c3c071c3811d43,0xe4807230e1c501ade0,0xd140e700bf0ba1cbc0,0xa075203a601c3c5121,0xf6077803b801d680ea,0x665f57ef77c3c18f0e,0x1e0c442cd388f080d,0x9a3c301e140acda3c2,0xf34566d1e1c3203900,0x8ac8f1013c07211e6e,0xd71e28323c48362dff,0xb1e2c0f1439abda5d5,0xe2c5bcd8f183de5f98,0x7a8b61]) (by decide+kernel)
def stopd8_31:=stops 40 [0x8f1de7a617e2a278bb,0x5f84ec42fd6e47f005,0x610b2f80168877c498,0x30bf2d88bb4c1665e9,0x5f004c58efe458bf4d,0x16648bd2cd0bf2c12a,0x17e13a48bf2ca091ee,0xfd6ec7f005891de4a6,0x16d477ea985f960cf2,0x961816676962ef2fc0,0xe13a1665f96101667e,0x1fc0160b33bc2ce617,0xccafadf1fcbbc7fadd,0x880b32f4605995a302,0x517f602ccbf0b3585e,0x280b32fc2cd]
set_option maxHeartbeats 0 in
theorem stopl8_31:stopL8 stopd8_31:=stopg8 (stoph 220 1933 [0x33e6c1abb3d7ae91f6,0x1c0cdc332e1f340cd8,0x50ccad9ba8ea3a186f,0x64861872df1cb119fa,0x59b09e5d3c64a41521,0x113d0b10cd8933b716,0xe83e73a691fcbc67ab,0x178f16227a61ade102,0x9d6c0e9a659264a520,0xcf2230fdf7e7e9e437,0x87864cf1323f0f0d38,0x327870c596f3ca691f,0xc339dcbd3f1e1929e9,0xc35bcb3c9e91d71251,0x1c37c9353df336a451,0x60c1c65070d0e9abe4,0xa90e7e9aed85abcdd,0xb795b7a8ca02a43d66,0x7dca7bd05480680a90,0xfbd75916d4d5d62d53,0x83859e]) (by decide+kernel)
def stopd8_32:=stops 40 [0xd2fc005995e166b8bf,0x44e7e961844e76965b,0x5889cef227985f9610,0xf2c2061de58294af00,0x30af2ca061de30544a,0x9e883fc618295e13a,0x81c53fcb080b73fcb,0x5841779fe584463fcb,0xfcb080fd3feb84417e,0x3f47f2c1fa5f880fd2,0x3fc40a897e584423bc,0x413e5827441be59408,0xe22613e5844c37c274,0xe97658a7cbe005841d,0x2c2ae5b964772dcb05,0x13af09fae51feb8c7f,0x165877ae18fe]
set_option maxHeartbeats 0 in
theorem stopl8_32:stopL8 stopd8_32:=stopg8 (stoph 262 1941 [0x161f066bbc50f9f5d,0x3de8054820bfa205d,0x1efc1a3da033bc7be,0x4f4cd353fbfdf32073,0x97a63e081ed0787c01,0x901f080f8007bf06bb,0x647c216f647c309e0a,0xb8df47c40635be3dd0,0x347c514e3dd8362cfb,0xe3f5934b1f185a0758,0xeb23e40963e3815de6,0xa3e601f2c0f9407c91,0xdeba68f9a29fd8c733,0x5de68f660de174e51c,0xbe9a3da030a3e70a7f,0xa81ecc1bef7ae1f3c5,0xc3e883787d00408c3d,0x9005204e9506703c8d,0x191ecc00ee07d2068f,0x3b8763c7d30cfd37bf,0xce4791da1fb87d400,0xdc0f8829b3f9789d1a,0xfae07d606647d50601,0x40efb7bbc7d206f638,0x3f647c914e3cc2b80a,0x3ec01ef00f961de699,0x331ed83bcd1f400a2e,0xde6987ce02f80eb167,0x833a1e7531f000f6e1,0xd30708387ca06d7742,0xf03080faa0c2fec4c2,0x7d703eb036df2e1fae,0xacdafffce1702903bc,0xfb23c3ec8f01d63c28,0x385c7da12e3de835d8]) (by decide+kernel)
def stopd8_33:=stops 40 [0xd2fc70a897658354be,0x77e82c5f8e985f8e09,0x8985f84e982fc00e2c,0x44bbae71fc01630779,0x960bb2fc00a895ea85,0x2c1da5fd758ff5d23f,0xd297c00b283bcb547f,0xf2c18a5fb609d27cb0,0x9d444f960852fabb47,0xa67802c88ef45309f0,0x7d788ff5de3f802c13,0x398fe002748f0013a5,0xc8665fd798f6ce63eb,0xa8fe8663f802d30cf2,0xb7e3f809847d7]
set_option maxHeartbeats 0 in
theorem stopl8_33:stopL8 stopd8_33:=stopg8 (stoph 219 2011 [0x1f5e546520e98b24b1,0x4b10da6279ab86762c,0x64bfca607e6d819e06,0x3ab66efbf5d1d41c3c,0x7db5d61838c97e294c,0x75c990c43e7cd9a62c,0xb165b7da66a1a58c4a,0xeba863651a7ecaafce,0x871df1e529fe222f73,0xac1be70e21b6f54500,0xeca2faef343e6f6503,0x9867a9b9db20b135df,0x8a7ae6e172a2a3f706,0xe97ced04ca27dbd917,0x4ce822eab9849c05e6,0x676e9cec403ac422b6,0x80ee0de8aedd6e6edd,0x2b981d63c2ab2f5de6,0x55b7ba4913d513322a,0x3b5e6ea7af1f60b9d1,0x9e833d1cc2e41e093c,0x4cae15f2c45a48bba8,0x141567623c2865]) (by decide+kernel)
def stopd8_34:=stops 40 [0xc817e58515e00c14af,0x675207790af72fd0d,0x8ff5f23f8022920778,0x525ed7e8fecee3fd7d,0xc611495e45248bd4c4,0x5d801092077802292b,0x8848c2bebfc7f1093c,0x4976212f0bf109105f,0x92bec0c7fb011fc708,0xe57d838ff60a3f8010,0x12f95e4beb8bf184b,0x7044103fc7046103bc,0xf8e080207796b902fc,0x6b8fe38248bf1c14c5,0xb1fc705113f6123f9,0x2c347fb]
set_option maxHeartbeats 0 in
theorem stopl8_34:stopL8 stopd8_34:=stopg8 (stoph 206 2031 [0xa894fba781d600ef1e,0x45b419f04f05bc24bf,0x80861b0b6915f45e5,0xa478a5fd92558a9b3b,0x480730cfe4d74688d3,0x66eb63e3a32df3979b,0x618652f9b4dd4a65f4,0x542e8f4c3e1c42fc7a,0x210fd0e9d92ce86e8b,0x2ef56182fe881be05f,0xdb24b6d32f87d80720,0xcc5b53b25f0c5fd677,0xd98a82e2d32fa7d74c,0xbfce986ced3b258bf4,0x9b8b8e0452c4970d30,0xab0c34299f4cfd74e3,0xba0520e78ee98be6d3,0xd0d17e4c14f3bcbe92,0x697432b74baee84739,0xbeb0b9d155b7a1d3ba,0x142ee5dae]) (by decide+kernel)
def stopd8_35:=stops 40 [0xfe30a3081de419e4bf,0x7e0061481de30a2081,0x30a30af6791fc61491,0x6149f6c30a5fd878fe,0x7801852bc615113ed8,0x81ee3201039c040207,0xbf205f008040e71100,0xfe190081dc3fa40be0,0x103ba010787f088040,0x1040ff403081de020,0x5fa00040ef0b9205fa,0x8207f8c7040ef13b20,0x5fa4c8fe01c103bc43,0xc81de40decbf11f20,0x8840ef007881de002,0xb8f7c440bb12f205f0,0x72205fa620]
set_option maxHeartbeats 0 in
theorem stopl8_35:stopL8 stopd8_35:=stopg8 (stoph 156 2053 [0xcfe78fe763bb9cfe5d,0xa535d0fd348f9e6f21,0xef01f2b0bb9f46c0b,0x268d3269505935a830,0x5832e92ea7b9a15e0b,0x570ccc0c58319540c,0x7d3322a23864d03160,0x99018b14c322afd1fa,0xe78e60d18be61532c,0xab90a7b9cbe92ba052,0x8f4af3f974739d0d30,0x98d4ac31f3dd31bc9,0x3652ffb945ba86fbe7,0xb0e5c29ecbe2e5c25f,0x9cfa3e320d4017cb17,0xe23cfba68a4566ea4a,0x42fa0e0]) (by decide+kernel)
def stopd8_36:=stops 40 [0xbe009881de40894bf,0xded0817fb8817e1e64,0xc817e60e40bf004881,0xc294815e035103bc33,0xef1841e1de206103b,0x6103bc62a2077d8184,0xe31040ff184171dea0,0x8a5f8f18fe3c620bf1,0x1040ff10cee40ff10b,0x20f0ff1033e40ff0c3,0x4f44103fc410787e88,0x40e2903fc405b903fc,0x81fec8816ec84103dc,0xc6205b888c40f71118,0xfc2644103f44422077,0x40ff10a881ff604103,0x4103bc4105c7fa810,0]
set_option maxHeartbeats 0 in
theorem stopl8_36:stopL8 stopd8_36:=stopg8 (stoph 309 2040 [0xdbcd1f81be0285fa7e,0x105f205847e40800b3,0x3c40a8205c1026081,0x7481a05f20643ac903,0xbf078481c040d8466,0xf530903019ede600e4,0x920741038081b040c8,0x81f14cbe40f066e97d,0xd207c78be41008fa48,0x320520664108317c5c,0x7cd3332f9a41182088,0xd35997d992b8e6f2c9,0xaf874c052022a9df1d,0x16ab209047959c6141,0x6564108a7ecbeb8825,0xfb4dd3104c39a7685c,0x8e45567ba6209c23cf,0x520016847b12346e7,0x20f3b8e4140cf74dce,0x9fe06d81a4148f4c05,0xe0db020ac10541954d,0x4014829905825b3307,0xa6417820b80ace520b,0xa84639154418032b2,0x54083204188748aa2,0x1480cb088341620cc1,0x7ae98836041a88e9f8,0x6e00fa01ffa44a1fe8,0x820ac45f41b0875190,0x20e44720e04b66414,0xd820ac10740822007d,0xe07d0208c0bf3eba41,0xf381480c41e020a407,0xa1fec7a413820901a3,0x520345d41b10e76643,0x417820b0107c083d00,0x820e010641de41888e,0x83f1ce41d064c41c,0x75c0a414cd97ef3108,0xef8fe37364567ef9,0x159a38b980a4080883,0xcc8543fe05430904c,0x7d9a2da0d90045c0a4,0x107608340017820cc4,0x7a00a41ce055020f0,0x20f81]) (by decide+kernel)
def stopd8_37:=stops 40 [0xd205d9c0902f971c7f,0xfec447f0990040ef0b,0xf453483c3bc7dc83c3,0xf0ef5041e1feb083c3,0xe00b081deb923f8020,0x4097fa0817e1de40b,0xf006081de007103bc8,0x207785d902fec4c7,0x816e29640bfb151fec,0x2a20778a0902dc60c,0x3bdb28207b876902fc,0x103bc7cc817c01410,0xe8882e3dc314817ed8,0x81de25640be004171d,0xf0172cbb2028af0088,0x2fc021ec03bec5e017,0x179c0]
set_option maxHeartbeats 0 in
theorem stopl8_37:stopL8 stopd8_37:=stopg8 (stoph 237 2113 [0xe38581b7b29e4e7c9e,0xcff7a3bae812c030b,0x25832acbc7778a052,0x4802afde8eeb279ee7,0x32acbe7f3c402f0281,0x3622984311de70258,0x909814801b101e7177,0xfc922fd397c5ff72a7,0x23df340c086ca3df32,0x73d3c5f4965a710807,0xc5e7d77914729a1bee,0xe7d8acf22ca2d85955,0xf1147594365cbb4d19,0xf5341ce7e5d1cde421,0xb10c03bc06493294dd,0xafccd31d4f3bcbe92b,0x91df10b44b3f90cd24,0x53efa210c00e4391de,0x4075136d012c1292fa,0xe40d4aa8eae95397f,0x380d3473d627582b78,0x550899a9536d51f41b,0xe91e27c514a694e2a2,0xb9cdc204448b1012c0,0xe227f30fcce6985f26,0x84c5f20]) (by decide+kernel)
def stopd8_38:=stops 40 [0xb1fec647f0038700ef,0xbfb1f1c32fec747fb1,0x70caf2f31fc70cbcc,0x578e1aa2fec0e197e3,0xf4417e3fa30af00386,0x18fe007f4afb211fc7,0x7e011e4af188f257d9,0xfec9c7fb251fd1ecf1,0xcafb2d1fecac7fb291,0xfb2f1fc01d795e30eb,0x17e0020e01de23f00b,0xf1fe3201e3bc6760,0x5fc0c45d808078ef11,0xda402fc0268077f280,0x3be005295e020123b,0x2064]
set_option maxHeartbeats 0 in
theorem stopl8_38:stopL8 stopd8_38:=stopg8 (stoph 150 2143 [0x17517cddaab64bb8be,0x69cd551df06af83143,0xc3e0d5d45962d1aa6e,0x2b29177f060bba32e2,0x60f1653dc3b25cc9b2,0x5ca8769bd6d1f453e3,0xf7376b6746ced75f58,0xd94f717cc9b32c58b6,0xcccc5f321df0d798b2,0xd681e20f590f5e7cfd,0xdd0fa8b3a7cbb27e64,0xcbb67e632278e6bcd1,0x3b8678daa2d48667f7,0xc9a6a]) (by decide+kernel)
def stopd8_39:=stops 40 [0x6625f9408fe50220bf,0x88500ef11002dcff11,0xf4bbb331fc00880778,0x7fb351fe00ab96f002,0x40587785ac02f9024,0xb8fe007403bf4402fc,0x23bece47f0bb805fd9,0x8604d17d00515e0202,0x67a3fd9d8ff28c1a3f,0x613595f6823fd9f8ff,0xbf26b585e8826b2f4,0x1812f8013595e4d66,0x922fed0c7f1813c5da,0x638604bb18118578c0,0x2d1c7fb451fc605517]
set_option maxHeartbeats 0 in
theorem stopl8_39:stopL8 stopd8_39:=stopg8 (stoph 153 2155 [0xda1747fae42686a185,0x314d173fea7e29bc8c,0xde426c9618dd5931e3,0x1ec8a286015c0d1470,0x88a19e1c4671aa467d,0x25f167645962a385cd,0xf7a57d4df6aada6f23,0xba0327de5c9fa9ee64,0x2a41e60bd01c81db40,0xa859aae2a244aa7932,0xacb711db4b353ade03,0x1f6b9e361af3b08133,0xba5fb68fb79f2b615c,0x3acd46df71ace1cb0,0x16f05d4ed4f58dd]) (by decide+kernel)
def stopd8_40:=stops 40 [0x3f801812bc606d24af,0x8e8882fc744615f696,0x8a82dc745417f69a3f,0xfe00744af1d1445b8e,0xfc613095f6a23fda78,0x984af261445b882612,0xe0253833e505797e00,0x44a37c43c7f1929c19,0x786dca2fc2e6517e80,0x1928cf10f17d000946,0xa3f843c7e9421e5f20,0x1d28fe412891fc8224,0x4bfb531fd04a307f20,0xed547f9460f1f728aa,0xac45ddab8fe0224a3b,0x72944fc]
set_option maxHeartbeats 0 in
theorem stopl8_40:stopL8 stopd8_40:=stopg8 (stoph 109 2166 [0x343ec87ee6e46432c5,0x18b6348781dc85d6ef,0xa81d60878043c836de,0xb2287e266f996750fc,0x10f61c43d8f3a43d08,0xd0c90f81c1745f7cef,0xfa577b9dc43e0f0487,0x87f1ee43e80f887e0c,0x408e6e8a4400f10fc0,0x830291043de22041a4,0x87110c08850c910808,0x88850e9110088700ec,0x1100557221c6b22181,0x16f99d6e9]) (by decide+kernel)
def stopd8_41:=stops 40 [0x5945fdac8ff288949f,0x17d6b63f809448ef15,0x4a3077ca0a52bcc5e5,0xc6fca8c5f861ca2f86,0xf282f4bbb5d1fc44a5,0xed847f24d945f5af8f,0xe9477ca08127f44a27,0xf0cd9460ffb631fc00,0x28cf0128c1de19b28b,0x94a8cf0e5945f5801,0x3f805128cf0e7945f0,0xcf0c5945f9aa8ff6ca,0x428af12b945f0094b8,0x7f4023e5fa07048fe9,0x19d2fd0000833bed9c,0x16d23fa0]
set_option maxHeartbeats 0 in
theorem stopl8_41:stopL8 stopd8_41:=stopg8 (stoph 102 2185 [0xe4f67fce8aca7bdac5,0x33be4143942f58577c,0x6f63de362bb8fdf1a5,0x977f13203ac3851438,0x20e03ae09b3617df3b,0x646500ba0d1433d5ff,0xb2862676132284e42,0xee55b0be7cc8cbf573,0xd3cb3ce2d3dcc28be6,0x1ab8f5f5b67]) (by decide+kernel)
def stopd8_42:=stops 40 [0x8ef0dd3c5da01878ef,0xd73c7f4037a5fa0007,0x43bc2e6217a806443b,0x7263dd008597c8004,0x4bf4188bb4098c1ee8,0xd014197e83917e9837,0x14c77a00098ef2831f,0xf40d0bf401fe5fa01a,0x6b245fb3d8fe819ecb,0x1fd009997e26648bfb,0xdd245fa01848ef133,0xfa01a12477a00048ef,0xe88fe8033c9f4019e5,0x37a001a8ef0b9d45ea,0x8070c3bc2e4615e842,0x30374af4030c1de]
set_option maxHeartbeats 0 in
theorem stopl8_42:stopL8 stopd8_42:=stopg8 (stoph 277 873 [0x235d7976224427bcf3,0x448057e7991242d912,0xa0224c1a80a2248206,0x3a4cdef244a8773e44,0x891283d1cdc86afbeb,0xb04fca127c878644a8,0x5a5b78952112e0244,0x8b288991ca7f5db226,0x1b571130312a964edf,0x409d5b8c9f973e4e17,0x3889b15f4fcb2dd113,0xc44b00913809d3f2dd,0x889e0e22647322741b,0x5444b834bce44e0c36,0x13e0dcf5f22682b762,0x2841a5cf91400d6cf9,0x74322841a50f3f0e52,0x4fc9a5c6aad0db41a5,0x173406dc1dba688a20,0xba688a304fd34a02d8,0x229067e2f74d4a02d8,0x5be86de08a319f98bf,0x14a25f5b016c4b2294,0x3f379be66f048a61a9,0x73806e008a40191403,0xace4530548a716f671,0x6aea948a2019b3fafc,0x484fcb9f22a02356e9,0xa857c2ee53f2a35645,0xc4560e7d291561d22,0xaa045407115c15915a,0x1b8876e6ff3915a08,0x9f8f372a9ff5d4c5cf,0xae1c8af1ee1b90e6,0x83530eaecf9c4d1c8b,0x3d48911cd98fbee458,0x458822946]) (by decide+kernel)
def stopd8_43:=stops 40 [0x22fc60cc95e1b630af,0x1fe8463f884232fd03,0x2111be20374bf40384,0xfc40cc97e1b620bf40,0x606e97e4ee3fa00932,0x2fd000586786dac2fd,0xcc97e1b61725fa021b,0xdb68fe3421725785c8,0xa65f90d8fe4361725f,0x1725f85c94295e172b,0xfc2e5517e17260bf1c,0x2e4af0b9445fa80b92,0xdb3832fd021f97e00,0x82fd0602fc684e0caf,0xe3bd7547f2d91fd06,0x201872fd006697e800]
set_option maxHeartbeats 0 in
theorem stopl8_43:stopL8 stopd8_43:=stopg8 (stoph 334 2226 [0x73b9a1bd0fe2ee6ef9,0xd182e674eb35821b98,0xa03740e0c7b806a0cc,0xe2d05ebe84fdcce86e,0xe4327ccedd3c8f64da,0xdc788d9ca34bd7f58c,0x586ec1dee66e9ad44f,0x1e4f82f2119d9ca49b,0xec391ba91e6bae8377,0x90fcd1fae647ae9f06,0x33f46b4b433b74f23d,0xb4c080bc12d474499e,0xd1c6fbba83781ee773,0x33a00b20328e1e38c4,0xeedc389f34a89f32b7,0xc3a181d89ba5779f53,0xf376aad9cedd16e026,0x753467630684d1d545,0xeefd16ad0c1aaea5a1,0xa6c83131c69794656b,0xae8bf538b4f930e8ac,0xba6e61fdf2d8c9ff7a,0x6e469f34b6c6e975f5,0x2fc1b8c2fa9f37a9fc,0x64950d905d12c2f28c,0x3958e0104254740820,0xd83791adcedd1c97b2,0x79450d0b97a2e5fb89,0x2e67489fb2e7c9cbf5,0x1cd05ddcd05ddceb97,0x789c8b269ee6cb037a,0xe86ad2d953d566d658,0x67d15a0b]) (by decide+kernel)
def stopd8_44:=stops 40 [0x307786e982ed75c7f,0xf001ba5786ea22fd00,0x3125fdb78fe803b4b,0x44678c68fe31a88bf4,0x421b657a04412fd000,0x6d95e4323fa208fe3,0x1fedc47f1a11992bc0,0x7e80515e00664af5d9,0x17e25a756578719d59,0x594af0e31652fd63cd,0x165705fb3e9a2fc4b4,0xfd02c7f67d1fedcc7f,0x28c2bc596ddcafb751,0x7e2caa8bf165305f8b,0x1c65f801652bd40b29,0x9687195e122]
set_option maxHeartbeats 0 in
theorem stopl8_44:stopL8 stopd8_44:=stopg8 (stoph 262 2262 [0xdf147eb9e3b6457af6,0x1472258ae656864a4a,0xc887cd25d703f80607,0x238587091916b18999,0xe0751d5ff4cee6bfef,0x2a3207583bd361141b,0x837d1e0c1c700bc029,0x5e81040dcc53394c22,0xbc55f5cac39794320,0xa425451f650e202d83,0x6094420bc5dad8f16b,0x1c1cbebcef9383e8f2,0xf60dd7732e1ba387c9,0xf7204186970fc1457a,0x4327a69e1741bf026e,0xbc25201f2e1f41c90e,0xc646ad1b0da0dfc7bd,0x1100bc1ceca2918dee,0xc6c9c37922307992f5,0xb0bad865c2e8fd72c4,0xbd70b89c7eb87062de,0x42ed5deb21f2102ec0,0xa5a17078f5f55758b5,0xefbccaaa172ae0879f,0xa185dee377be58b10e,0xae97de2a3b7443058,0x135c2e261a]) (by decide+kernel)
def stopd8_45:=stops 40 [0x76bb668bf0e33c68fb,0x9838cbfb791fc38cf1,0x5f8718c2bc38c917e,0x70719761c6b0bf0e31,0x71a22fedec7f5dd1fc,0xdc4b4244af001c6578,0x5f9c29a2fc244c1a3,0x244916e12310b70917,0x4417e12230afb7d1fc,0xf091305b8e0912dc24,0x91505f848aa2fce147,0xb89689b95e00244af0,0xc916f6fe3f89b98347,0xf137105f89b8c2bc4d,0x26e578e1372dd77c7,0x2d3068ef12d3c68ef0,1]
set_option maxHeartbeats 0 in
theorem stopl8_45:stopL8 stopd8_45:=stopg8 (stoph 202 2277 [0xb75f5a73ef357e9c9b,0xd797696ad854c69acb,0x7d2ce6ca199f5e5eae,0x75e3cc8f5c2e971e2c,0x2a0b85c86fe0cbd770,0xc2c47166a19e0baf1e,0xc6774db935d0384111,0x4524ae8bac319e3c51,0x707ea67f6a793c126e,0x70c2df5ca353a86d7,0xc8ed7672a6b417c9eb,0xe538c70722a0e24791,0x85879d898b892e1b63,0x15fbf5dd72132e6383,0x80f50279fcb0f3f543,0x682f176ae4fe5ebc5c,0xcb03978b21f728cfe9,0xa06483b639ae588ebf,0x19e6b848b5cc921838]) (by decide+kernel)
def stopd8_46:=stops 40 [0xa37c2bcd17e27668bf,0x7068cf00e0d19e21c1,0xfc55668be10f705f0c,0xfc15ee0d1fc27ee0d1,0x346f382468fe88e0d1,0x60d1fc39c1a3f8438,0x347788f9a2fee047f7,0x5268bfb83345f80083,0x5f85b9a2fc9c4d17e5,0xe347d8c3c68ef19d34,0x78d1dea8f1a3ecc1,0x434778e29a2fd7847f,0x1ee25e68be3591fc04,0xfc468bbc468bf4c60d,0x4c68efe4689fe468b,0x1a2fc554d17e35a3f8,26]
set_option maxHeartbeats 0 in
theorem stopl8_46:stopL8 stopd8_46:=stopg8 (stoph 172 1831 [0x2b02b23bc0a8ed7fd,0x8f73bbc43e024001b6,0x104c24800648f0043e,0x240c12043c44083490,0xc088504818f120405,0xb9522200aae4438711,0x2bf317ae4d5f3f28b0,0x6dd0c99b76deb2410,0xce5cff24478376c905,0x337ccd11ce3d27673e,0x35ebfcd8d983f28f5b,0xcc2f34c8e801eb920c,0x8241c589061cbd1bd9,0xe215d43241c7b3e449,0xd1e4840e4dc552b891,0x6b6484030a4848af85,0x27e39dbfaf89ab5bd7,0xf4f921629fd9214358,0x21a386a4f921839dd9,0xe4870f0410f04848f1,0xf1e4860243c3890b1a,0x2444122001b01c2d67,0x9f227c185f3ef5759b,0x9121]) (by decide+kernel)
def stopd8_47:=stops 40 [0x1fc0123477aa2468ff,0xc33cd17e4b668bf375,0x46f01a8d1dfa8c1a3d,0xc9dc417e30c1a3bd09,0xa346fc6345f89e9a2f,0xc7bcd17ea041a37c42,0xfd0689fd068bf5e31f,0x1c7f387345f801c68e,0xbf1f5345f8669a2fce,0x468cf0060d1de30e68,0xe1da68bf18d505f805,0xd17e0141a33c49cd17,0x4470af2fc51a2bc68c,0xb2fdc2f297ee2e14bb,0x7f2fc2bc4ecbf13f13,0x5c48ff70e3fb86]
set_option maxHeartbeats 0 in
theorem stopl8_47:stopL8 stopd8_47:=stopg8 (stoph 228 2320 [0xfc9131af5fd405b1e4,0xc0bd0588f92aa0834c,0x386542450074a10de6,0xdc7922c091501d3077,0x648a8373bb3ee874e2,0xd7122e15f891616b,0xae1c9c69b7dd9e5075,0xe3fceb06ec3b5cd166,0x1f02b4052acd4e855,0xe3dd709ccc53237079,0x4600b85c06d80ea447,0xc105048c86757cfeb2,0x11f20ea48dd9c91a1a,0xdc3ac1cc9180a0b5cb,0x4d9f5dd2464123615d,0x7a48e83123835dd285,0xe460384064e3ef0384,0x6d7cf99d24783b9f7,0x524782bf33c42c491c,0x23e0339dc247832708,0x7583a22bfe92401d29,0x9080414055c3ae11f9,0x75e3c6c9c112401c4,0xf924781242092219dd,0xc9797a1eefd0f747e3,0x8035c4cc6f39523449,0x247c191709167541d,0x12d89240e92460c491,0x8249073add81580925,0x7372b624902aeba492,0x35b]) (by decide+kernel)
def stopd8_48:=stops 40 [0x304ecaf67f1fee2c7f,0x65f89dac2f4409d97a,0xb09d97e27660bf1c27,0x8bf002765789dae2fd,0x55aa2ecaac615e5564,0x383bc015595ebce3f9,0x3f2dc009fb83bc4fc6,0x2bee347f13fd45ba61,0x7ef0bf13f105f89f8c,0x88b713f505baf48fe2,0xb84452fc009f95e27e,0x800af70778c0af7077,0x4c15e5ba248fe88a3f,0xf2fc405797e302bcaf,0xbd617e15ef0bf0990a,0x15e57857a22dc2]
set_option maxHeartbeats 0 in
theorem stopl8_48:stopL8 stopd8_48:=stopg8 (stoph 157 2342 [0x55d16afbd9f6f5d87e,0xcf0334075f55daffb6,0x43194c7cdd6162ccbe,0xd305a806edad157e8c,0xe6e82d43cef05a83a6,0x80b500edec87dcda54,0x54c37816a03858acde,0xef8ada03bc2b4f5572,0xf63ec1c71991fa2abb,0x3b8d95c5357734c71,0xfd1402b0133473d02b,0x265da02a74c056044f,0x2b000ae3c02b802b0,0xde1f47c805608a3a86,0x1ec780ac001587c0e,0x44dec48b6af736fcf,0x1c4c402b]) (by decide+kernel)
def stopd8_49:=stops 40 [0xc88e0ef5eb1fee3c7f,0x88bbb911fc04470778,0x4c648bf2637048ff71,0x648bf2631fc98dc17e,0x8c7048efdce091ff72,0xee0beb951fc0382477,0x7867b827cc1dc13e4d,0x30778e18e0ef7014a5,0x37d9382fdc7e2f8638,0x1572fdc05e976d8438,0xb5705f04c807067b8,0xc7f00e1619e126e0bf,0xfe007383bf0382fd12,0x7060ef0cd705faf68,0x17ee04e4be231705f0,0xd803833c415c]
set_option maxHeartbeats 0 in
theorem stopl8_49:stopL8 stopd8_49:=stopg8 (stoph 125 2355 [0xe75bbe0c315fa8ef36,0x1c09e5c7e99d7659a5,0xe0804704c7ca3f5381,0xbf0431c31657d33c08,0x7ffdd456ce01783062,0xd47d33031576d330db,0x1999e4cc83eb915c57,0xe76185810334226b02,0xfd46cc62f3eeb42798,0xf50cea3a81864b9e76,0x450acc558e63323e6d,0xf4265b51b116bfebbc,6]) (by decide+kernel)
def stopd8_50:=stops 40 [0x233c215c17c18ae0bf,0x3faf78fee0515e01c2,0x7f3cd1fc018795f72e,0x5f7363f801a72bee64,0xbee7c7fb9d1fc03409,0x897f74223e5f803d32,0xc58fe71623e5f88faf,0x88f9c495e23ebe65f9,0xf95e23eb8bf6c23e5f,0x71fee947fba31fc008,0xbeea47f6c0020cefba,0x63c6fbab1fc0041ae3,0xd78febea3fdd69e2fc,0x8ff76278bf00d0657d,0x1f195f7663fafb]
set_option maxHeartbeats 0 in
theorem stopl8_50:stopL8 stopd8_50:=stopg8 (stoph 152 2344 [0xbc5c101ec06bea87dd,0x46a93ddca24c8239db,0x78943049f024dc272,0x11624a20161fceb251,0x2cd8928a3987928a3c,0x2e1f0b963e37983e16,0xdca2f964ca9bccee2f,0x2ecf928e25f3928c2,0x4609fa929233f29290,0x4a48251c37c3ecd989,0xc1f6aae6cf8b9f96ae,0x42e940d81125207b14,0x85cacba8b25282b8b5,0xb7c3aa4a585730b145,0x8c4a46699ca76a8387,0x7a8a4a58252824226a,0x6c4a608f30fc4a60f0,0x53407879d64a68f5bd,0x112]) (by decide+kernel)
def stopd8_51:=stops 40 [0x55257dda8fe18e78bb,0xfca54c17600aa4af18,0x554f17600a54afbb71,0x89f1113c4f8889e2fc,0x50d12ef006897a1d27,0xbfbb91fd7e4344af15,0x45f1110d127c444344,0xa43449f0e90d12fc44,0xd12bc3a45f0e91fc3,0xfe00344af301a25d8c,0x27a78bb004e257ddd8,0xe27a16e5d8a585b97a,0x82dcbf1816e579c68f,0x3f9bea827c005b95ed,0x7fbbf1fcab4f17777a,0x2819d27d7f4]
set_option maxHeartbeats 0 in
theorem stopl8_51:stopL8 stopd8_51:=stopg8 (stoph 145 2382 [0x3e8faacdeabb0602b0,0x7821d889527f362e2c,0xd61b3d450f5da18786,0x3ee0876874d32edac3,0x818004c08a0e0864d3,0x8a018e0600068d31b,0x7e3c06003a98bc864c,0xc700c50e0c2cf430cb,0x18a125403143a5eb0,0x834b7d1ca766e02d42,0xee1d904c17724b8b0f,0x76c43e7402f06f1c36,0x4d45e62ca4be6d6ebd,0x172baed77311c08b9f,0x8a092c08a0]) (by decide+kernel)
def stopd8_52:=stops 40 [0xd2bc675713e33ab8bf,0xbdc78bf0953c5f8019,0x78eb0a53c57aa3c48f,0xf2e3bc62a3c758c30,0xfb1060f1f7f8f17e3,0x16d3c5de2305d983cf,0xcd3078f929d3078f9,0xe3ac61cf1763ea78bb,0x729e2ec2f5517600c1,0xa5aa3c7ca3eaa3c7c8,0x75b65478fb1413c5d8,0xfef0c7fbc11fc02a3c,0x78ef15d3c5d8d29e2,0x3bc34cf17778a3fb60,0x853c5fde38fe00f2e,0x6217e78515e34678bb,0x1a1]
set_option maxHeartbeats 0 in
theorem stopl8_52:stopL8 stopd8_52:=stopg8 (stoph 168 2393 [0x1f4ace592b629e7d05,0x47b97d48a1934cd3f6,0xa6cca81c7fb4c50ee,0xafca6d0e60ef85a1de,0x60efc5b8ff59ea8cfa,0xb495254d61cd87971e,0xcdee079e53b4bd76a6,0x18381e202cdc2a52e1,0xaf5d681cc6c3f22cde,0xcbaf2d9d6ca737c96d,0x63abe80290152bef9a,0x408a0e0eb0cc25c8e1,0xe074c54d76c78a1ebe,0xbeb0f966ed55d7a860,0x618287ae98e735976e,0xda1e380bfc4bafb35a,0x5c412a9c2f41e48f75,29]) (by decide+kernel)
def stopd8_53:=stops 40 [0x5e0048e21df12f24bf,0xd0a3f891882fc48c61,0xfc0441533bc009195e,0xf8c1532bef2c7f5ff1,0xa995e2a6f0bf102a65,0x23b5a442ff7442fc00,0x8848fddd1091fa3221,0x78638c2bc0442476b4,0x79e3fde68fe18e6265,0x714afbd11fc006395f,0xec40443bc00e295e30,0xea8ff7a63f9d88827c,0x95f7ae3f808837a77d,0xbd784f881bd27c60de,0x88768e48fa006f4af1,0x440a52bc026]
set_option maxHeartbeats 0 in
theorem stopl8_53:stopL8 stopd8_53:=stopg8 (stoph 152 2410 [0xe11710ffd286656cdd,0x1e61f8d4f40e6069ad,0xab3074fcc86289f4c3,0x755f029829dcea5b5,0xcf05303bd5f43a60a6,0x9c058b829823e0c161,0xfd37a3fb4053053889,0x9983a660fd3f6d0fd0,0x62af3747930b8b830e,0xc3e133c0b7042e9765,0xb8bb5bbcd9bfc81e26,0x54576bf7d0e31c3e8b,0x49b544e21f5b587e8f,0xd3782e60303e3ca479,0x1d4f]) (by decide+kernel)
def stopd8_54:=stops 40 [0x2dc6445477d81910ef,0xfe8885f8dfc42dd944,0xb23f801d10ef881025,0xff600443bc2ee217b7,0xfbdd1fc0445477ded8,0x1111dec023fb60110e,0x51fd80c7f8828af01,0x2fec08597e21660bf6,0x16b8bf502165f885aa,0xbcafbdf1fc008595e2,0xb1c98c1e69b017a004,0xee45f8e4cb8f71d88b,0x1de98204bf1c44a5f8,0x74c738e4d80f500393,0xe4c738e4c1027b8e0d,0x39182fc00]
set_option maxHeartbeats 0 in
theorem stopl8_54:stopL8 stopd8_54:=stopg8 (stoph 154 2418 [0xcd2bbc3961abcd3579,0x78bf721abeba5320b0,0x91f43122e8ebf2aea8,0xb4c1ee01c4189aad91,0x11cfb752c14c6eb065,0x1d40824729ae7f8417,0x43f3d182e203ca0418,0x9e0bb81711e02e8260,0xb679738a81710f2d07,0x4206f8e61f6cfb7bbf,0x3f0996a074a568a0f3,0x4cc7aeb96e5a6db7c1,0xe35b0faf1f00bc07d7,0x984e05287166ba3b69,0xb8e5b0e948b2c0e988,0x3a7e64879c40c13586,0]) (by decide+kernel)
def stopd8_55:=stops 40 [0xe70098c1de60894bf,0x77631176d0e3f804c6,0xf130397603115eab11,0x1cbbc41a25de24432e,0xed4622ef15f097789a,0xaf1222ef12e2edb622,0xe98394bfbe31fc0622,0x5a247f4c1ce5fdf28f,0x6e44fb6e45fa61052f,0x5fa60a12fdb004c77b,0xbf92e2fcb6c7f4c1a6,0x2227d30c497a0132e3,0xbfbe7e45fa222527f9,0x7b2e45fdf48ffc9824,0x1c8afe449e5]
set_option maxHeartbeats 0 in
theorem stopl8_55:stopL8 stopd8_55:=stopg8 (stoph 211 2441 [0x7cc497e7ec5c4d87d7,0xd61d05ee5389bd1490,0xe0ebaed6f827e39b75,0x6acb339ec684d802e3,0x27e1bfa884e2dd69d,0x7e1be589084ab75d3a,0xfc37f5ebad254a7482,0x7c3f2cb6f827e12504,0x364625387c9c13f1ab,0xa6129fea90683cb1a9,0x860e11547e5027e12f,0xf016421f2942eb656f,0x244a02c874f95a2ab4,0xa07dc9e03f43b14f08,0x40f11cd9ae7881f4cf,0x8561060951945d880d,0xfc658bb5e32a5c02c,0x731b59f31e207dc9ef,0x199fd9ec650644b13f,0xbb4f35a02e8475e6ba,0x4fc2e979d33f627cf,0x63aa06a367c02f0035,0xdfac700d41095a0c4f,0x403097a0f98ea81a8c,0x5e00d]) (by decide+kernel)
def stopd8_56:=stops 40 [0xf0e11bd30a2b6fac7f,0x952f905c917f7da48b,0xa0ca97fb8654bf0f31,0xf800f32477b40f32fd,0x80f32fc607995f7de3,0x17f7e248bf001e6578,0xa8cbf0952a32f90749,0xdc12a5f8aa84a97ed0,0x22ec22c917ed0254bf,0x89a48bf341245f8459,0x25491de12aa891fe,0x7a268fe1163d8458fe,0x5e17e20254bf1812a5,0xfb012a5f84a982fc25,0xae2fd404a97e12aa8b,0x1b8554bf0012a5784a]
set_option maxHeartbeats 0 in
theorem stopl8_56:stopL8 stopd8_56:=stopg8 (stoph 265 2468 [0x7509d203c0cf094a45,0x194a15327505d4a95e,0x710789012325044dd2,0xdf402e007a5b273f00,0x95a836a56af4284ec0,0x49112a227690ea5129,0x40d33c340fc1e7f784,0xabaec613b4068c5cde,0x85679a061bc2c21a33,0xa1990f0b335cc32669,0x997120fa0d703f079f,0x6047032338a86cd1e1,0xe08ce041032412b09f,0xa986c06412d159504e,0xc8c13e04b5459a9c5a,0x4106ccfcc6d0c893,0xc023833879fcbb44ef,0x1c5cac30b0fc8aca6b,0x6a8cd852ca80c8254,0xa63d31250505c2e019,0x4f00eb5b2f2c14a754,0x12b08d8af90ca82560,0xae99b012b04d5f4c4c,0xac6327372032095534,0x1902bcfbae7fca104,0xa494cce15b07658e7b,0x4609580f2815c07630,0x4ac783c3a6760b0985,0x4ac1a30a13c80b170,0xba71eccdfb674]) (by decide+kernel)
def stopd8_57:=stops 40 [0x22fefcc917ed0554bf,0x38554bb1551857b459,0xaa95ed163fdfa8fe,0x244f888922ff0122f4,0xc3a4913e1d248bf111,0x48bd681a25fee0d12f,0x7f707f97ec8916e312,0x3fcbd681fe4fee0ff2,0x5ec83fcb7bf71fc624,0x1fe5787fae2fc607f9,0xfdc36648ffdcd0bf00,0x48efdda891fa36648b,0xd2923ff72a247fee18,0xf70024779d2922ff71,0x3fb983491dfb801233,0x1b8c17fb8717fb841]
set_option maxHeartbeats 0 in
theorem stopl8_57:stopL8 stopd8_57:=stopg8 (stoph 161 2516 [0x3b975c5e334a2f5aa6,0x5ebae9d92dc6e54bf3,0x2a637fa32e186f90f8,0x30ccfc34cfc3a69efb,0xb80a301867a1a01200,0x760c72deb96078c30d,0xc05580d3e86860ede8,0x2ac00d403ecfa1adae,0x9d2386cfafa4de4770,0x649e799e5544047075,0xaa602400bd7f41bf08,0xf6f5c3783172812005,0x40b5a5e0c5a1615b4c,0x507170cee05586c017,0xe155168b8cf5f3783f,0x47eb9b0e98d00a30ae,58]) (by decide+kernel)
def stopd8_58:=stops 40 [0x770023f72227ce947f,0xccbf1bf245b882922f,0xffbf91fda1d993ed0e,0x91fa3d248bf1e96848,0x8d245fb41848ef69a8,0xfc0342467806848ef6,0x830af68c1e5f8f4b42,0xcd0bf68f09f68209f6,0x9b42fda347f6860bf1,0x684fb6685fb45c5f84,0x6847806857b4444fb6,0x780d448ed1c9245e80,0x2477d81848ef0a5245,0x84971dea06123bc62a,0x917f18916e18648bf1,0x99c]
set_option maxHeartbeats 0 in
theorem stopl8_58:stopL8 stopd8_58:=stopg8 (stoph 185 1880 [0xc841405d01bb576beb,0x13d209e804f5073240,0xebe4ec0b7a1e7fefb,0xe30a0558276813d63d,0x6702084a4dd8749ec1,0xf7827b813da11ca2fe,0x277867e60c5cbee7e4,0x33793e02dece4f68,0x9dc4ef0b78b26f0136,0xe98c4f8827bc13d81,0xb3f02ac3b27cc589f2,0x47d5c9d50055802ac5,0x11e4f6cfcc4fa827d0,0x9f719f811402e949f6,0x6c13f231bb9f313f00,0x802ac13f633e4fd027,0x4003e206c0f4c0c055,0x209fa01e4fe0244811,0x807a708bdd4ab4193f,0x5609f304f9021a4103,0x3ee09f604fa827f401,0x13fc09ee04f1027e41,0x183072f4c9711127f8,0xf24ff806fc449ef04f,0x9ab8f3f373f73f37bb,0x80fbb940009cf1cd5e,0xcca94021d8999fa028,0xa0202f19a2a93a03d0,0]) (by decide+kernel)
def stopd8_59:=stops 40 [0x4097fa0917e3ee48b7,0x6091de007123bc90,0xd1e3fb47922fefec7f,0x1df615123ecabc917e,0x48ffb02be48efb0009,0x9c78fe71e48bf38f54,0x5123bc394917f7fa3f,0xf873922fcb6c917e01,0x2477b65048f7127245,0xa24917ed80123bc028,0x8f70d3245f850922fd,0x1123bc0125c77a224b,0xf8fe48515a48515e01,0x11fd8447f0062e57df,0xfc96d5176009bcafc0,0x96cafc031]
set_option maxHeartbeats 0 in
theorem stopl8_59:stopL8 stopd8_59:=stopg8 (stoph 249 2535 [0x401d3cfc02f01a07d5,0xac26b8b970e4c89f,0xbca04050180f264fa8,0xc9f6092e4950737335,0x2ca503034a694a0502,0x3985955281c1bcde17,0x8a0ee0a646d33e8ae9,0x5b04fefabf294100ce,0xdfb5c5941215940000,0x414059ad516728243b,0x3a01780d19a3ef7699,0x639472fcce15b094c1,0xf043e0a0c19f872941,0x6890699ca0b0e9446,0x4c3ede4fd037803905,0x3aec4d4c3c3283847e,0x3c13f03ccf285700b9,0xf283018a1018f5e528,0xebfb3ca10068941e33,0xb8a110ce4fc8cfcdfa,0xa9626e41fe94240587,0x101e6f31327f45bd1c,0x50a854a1405098f407,0xb900f2860142e0a160,0x827c02e36762827240,0xa17780a1009fc04f8,0xe961a6029cda8fea9,0xe0a05050182ce8d6a5,0x220a0e050682828140,0x7687b210f8f3284814,0x21ee94323185dadadd,0x1603c5c1a411f14320,0xbae5dbaf3e3f26f88a,0xf1e43e14306]) (by decide+kernel)
def stopd8_60:=stops 40 [0x51fcc1d513e60e38bf,0xcf6132ff01c33cbfc0,0xda57b60cf2ff0247f0,0x80cf27c706797e19e5,0x97e0033caf0cf544fd,0x5f51ce0076a3bf5040,0x3b51ce3b50409ee383,0x17b8163f80d460e700,0xb601a8efc0d1fc2ef5,0xa523c405295e25237,0x5e38294af0a5784788,0x14a57852aa2bc294c1,0x1862061de14a88af50,0x15e2067e3bc30c615e,0xc840c3bc4f4615e33f,0x18af103231dec8615e,25]
set_option maxHeartbeats 0 in
theorem stopl8_60:stopL8 stopd8_60:=stopg8 (stoph 170 2586 [0xee7f94f36bac588757,0x313f3f1705daf9d33e,0x1bc45cb8d3f9536544,0xba887d6cb2a47e9870,0x378301e2173a7f2a6,0x10e82c31c0528b78fc,0x2e943c531143c0bb69,0xc0a2203e256d392594,0xba5d2930054dd51177,0x19c37cb00cf0d88c90,0x3851508df477f39ae0,0x2e1dcdfa64d96fba9a,0x967a02d034d643b28,0x1300df51c42e653e6,0x5c1a804c0766e701f8,0x84406a1167cddcbb14,0x8168de9aea7a7101a,0x1f037ddc4b007d003e,0xf8205ae4987e81f0,0x1140fae]) (by decide+kernel)
def stopd8_61:=stops 40 [0x2bc40c30778e1030ef,0x5a30af183e2578c267,0x778fb8c2bc6fc615e5,0x6a95e30c3c3bc70c78,0xf1c5ea578c0ef2bc60,0x386183ac6602bcbd46,0x778e18b8ef1ca061de,0xc0813bf40c2bc76818,0xf182da578c1212bc70,0xf52bc606695e305c4a,0xe30c24af18718578c1,0x7630afc0f1bc615795,0x578c30b2bca84615e1,0xa595e308c4af181ca,0xef14118578c18c2bc6,0xc9de1ce30af0e75030,0xa0609]
set_option maxHeartbeats 0 in
theorem stopl8_61:stopL8 stopd8_61:=stopg8 (stoph 116 2601 [0x40b70689a977aa0608,0x5ec875550ee76cc5dc,0xa0e8df4668e67997b3,0xeda7edacc09d098d7e,0x78f870cc61d5d5e3e1,0x37cb3187578c6fb995,0x5b6cdebb2fd3b26f37,0xee6fc53d9bb8b3ee37,0x7ec59810e1cccdebb0,0xa75668d730fe3eb317,0x71342bd8b2aecabae2,0x35deb31e]) (by decide+kernel)
def stopd8_62:=stops 40 [0xc2bc607695e304e4af,0x940c33d40c44678938,0x378c1f32bc60d295ed,0x8c15d2bc414615f822,0x98de3058caf1814257,0x9e1a630af0c51857e0,0x4295e304acaf188971,0xf1a318578c1892bc60,0xd32fc430a97e6ce20b,0x9c62fc30c74cbe0c31,0x7e187f8bf843a6578e,0x8ef0c30ff2fd90619,0x30c97e18708af0c311,0xef107325fa2a882fc4,0xe3830c41fe18782a20,0x445f9cc8fe0030c41d,0x30caf0c3]
set_option maxHeartbeats 0 in
theorem stopl8_62:stopL8 stopd8_62:=stopg8 (stoph 184 2607 [0x148447d05340a400d4,0x3cd948b83f8b7dcef9,0xd96604e07399b2e6fb,0x996628fd363cc2590e,0x29433172aefd7536fb,0x3519e618e8b3f4d1a0,0x44fd1d66ec14e02918,0x1b007e19f48664869e,0x2600a6bb14981ae17,0x42c037049ac82928e7,0x47668686769fac980d,0x19f53c05e0632403f0,0xbad91e615202f03785,0xc976460370f58c676c,0xd9ba646e6513f1c4f5,0x130008316fc1bbc713,0xf4f79fb99d14986330,0xc017801060c1f2a2c3,0x89e2879f4753c0aa85,0x14f70e4405e0d]) (by decide+kernel)
def stopd8_63:=stops 40 [0x7e45a20bf22d11f8ff,0x8fc77b0d882fcbdc41,0x33ff8be19ffc5fe0b8,0xf8bffcf0bf11f9e1fa,0x8e2fe2fff05b97e27b,0x7e2bc442fc77c6fc5f,0x47e3bc26447e3f61,0xff8c17e5ee3f9168fe,0xea3f17ff9517f63f17,0x7ac417e03f15ff9717,0x4b71039a5f8f5882dc,0x219f2bd90cf97e2073,0x8787ec6785fb2785fc,0x1c21e1fa2233c3f590,0x8af6427a5f8830f0fd,0xe6c417e27b0]
set_option maxHeartbeats 0 in
theorem stopl8_63:stopL8 stopd8_63:=stopg8 (stoph 239 2629 [0x2c9c05f11e2850c2c5,0xedf500770863235429,0xa84c9e583cc13f3385,0x7db2a4934a900fc059,0x9a3cffaf81303d9f36,0xffcb6ce5985081302d,0x809c531596e80ee0d9,0xa4e009802cff4300f,0x6810611df9d0204183,0x9e9b2e8a1780464e2a,0x3a013005e1029405c8,0x7e00ab83792be626af,0xa922761405f1acf00,0xe992c82dba80be25e3,0x303d1f3479fe1c0a20,0x2c11eb696fdf2c5081,0xc3c16136204c067150,0xc2958162e04c07712,0xdb23a100ac33ae0130,0x5e3271a7f1751bced1,0x3e848b2289f8e76461,0x7a0350f43070f1313e,0x1f000ae1d0fdb0714,0x8f67c5f468c2abf9fe,0xb17567f3fc6763e0e2,0x23d514ff666362cc2a,0xd326178027c7e980d4,0xb547006f09e716]) (by decide+kernel)
def stopd8_64:=stops 40 [0xb1fc4f5517621874bf,0xbf13dc1b2bf0647f39,0x61f2fc009e95ed84f4,0x7e2052cbd10c425f88,0x16e5fa1c882fce3441,0xff074417f082dcaf64,0x714bf101da5e886232,0xfc21c52bd90e296ec8,0xa317e2307cbf105125,0xfd6508af642211dec,0x307b8e6420f7099642,0x6911077882f92fd908,0x2dc7322dc0321077b2,0x8bfb0c8bf2f91fd918,0x8bf64a0b764a0bf64a,0x6488b764b]
set_option maxHeartbeats 0 in
theorem stopl8_64:stopL8 stopd8_64:=stopg8 (stoph 205 2651 [0xe1a6ed764fd23e667e,0x7d1fc74d5f5143ad23,0x2d035d437b9ba219c8,0x6f118d78c92ed153c0,0xa7fdef403783c4fd00,0xc6af6a0c1c2c645ed8,0x8ef83f300b40d74de8,0x36d22ec6354b51adce,0x9006e003e08e789f6d,0xe9ce88cfff7e7ac233,0x32301a827e4cd17c99,0x69646f46327e03e017,0xafea14c83b80fa11de,0x8901a81a42a4f2c8de,0x5610a12a9b7fb4e2,0xc78b13f37a791b68e3,0xb40ba638cd193eb01b,0xf4647b4617b603e001,0x368b202c81f006d11,0xc4f6cff79935a1923e,0x26b5d2980d423f1f8c,0xf3e99f26a85edd8ffc,0x58ce4603504f]) (by decide+kernel)
def stopd8_65:=stops 40 [0x1097e01915ec9a44af,0xf103125e884572fc46,0xff2be307f96f183fcb,0x5ba5f882dd8c7fc20,0xe20874bf1043b18ff1,0x3bc884417e4422231f,0x315e221463bd0ec446,0xc2231fe1322231fb0a,0xbc446307b8e1118f71,0x8e8c5b9108fe004463,0x881457808c57c6445b,0x183bc7088477881456,0xfd1491f440a497a221,0xbf0991060fd0991c20,0x6932fc407797e20354,0x7e3840ad9fed263f8e,0x40ad9]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_65:stopL8 stopd8_65:=stopg8 (stoph 356 1337 [0x83403b684700d4039f,0xa6a003500cde677f04,0xa730539000bc14d60,0x53b801a814e82994b8,0x829e07899be00bc7a2,0x80a7a19f29881ac53c,0x909f6cc53d829e014c,0x627701302ac00d40a7,0xca7b0e81f43d3405a0,0xb7d01dc0a526037a31,0x337805a08dd723343f,0x68c746e81f43d29f01,0xadd67a3a6f1329f43a,0xb315000a7f053f097,0x80de23fc87fbb12a04,0x814f80d31958950419,0x34c03e820dc47d501a,0x801f41070006d053f0,0xe3b30300ba0a250541,0xfe80da0a84053f84f8,0xe314b60a820540856d,0x620e40ede05e20afa,0xba15288c150a007c,0xd5ff15100c54382a18,0x62543030b2a2410740,0x816d01514053d0e8bf,0x6545831b1c4a870037,0xd40a801e327e54406,0xba007d041d8f9e858,0xf8e25140a7eeb2a0c0,0x194523d9625460d7d1,0x176f0fa254708951a3,0xde18b80f8009405460,0x389bcc2f1c83c11e6,0x344405d16f2a1400f8,0x93c147c00c6001582a,0xa0a6a041e81f581bd2,0x4147a03c0c61e87950,0x5c0ee005e3029f8293,0x5829a43886f041f01f,0x4802a3c150609dc053,0x5b506952205411ee5,0xc0a6d054982a48151e,0x2a0a94052d02a1c150,0x6c152e0a960698ca95,0x15100a6e14ca901129,0x44829c0107e0c5280f,0x6815323c54c0e4a9c5,0xc1080077102bb92a2a,0x953a15ca9b054e02a6,0x10f1301946b315380d,0x2979522252a280a03,0x98701bc4499a2f8a9e,0x9400378166c2e76c2e,0xa95068fabe56dbbca,0x1f8172]) (by decide+kernel)
def stopd8_66:=stops 40 [0x8c07e8ad8fe3856cbf,0xc7081933f44602f470,0xef1c2171fe384183e,0xef1c20204ff1c1ae2,0x5c4bf102da5f801c2,0x8c7f2df1fcb7c417e2,0xfc407297e004183bf0,0x220bf183105f882312,0xe1ce20bf6c2151be28,0x297ed940837c409c97,0x108b65f881f32fc40d,0x1425f8815d2fd16c7f,0xfda54417e2058cbf10,0x8971be1a620bf6951,0x1fc404297e204acbf1,0x14f982ff09c7fc25]
set_option maxHeartbeats 0 in
theorem stopl8_66:stopL8 stopd8_66:=stopg8 (stoph 246 2719 [0x936302e42230e80378,0xfb900b902c06f0a9ac,0xc8f246260378478cc1,0x8d0a8615f505a2a805,0x3a7e6b6a86838d49cf,0xcb162e1915733a2cb0,0x5734b17af8edbe3bc3,0xb61e9c151c73c638ef,0x6083c6c96468a2d485,0x2ba9a1998a93182160,0x5f284e9f217d4dd31a,0xc6b0ba6509566ef8c8,0xc9443073c6a7648f85,0xd035d6e4614e1016e1,0xe615deaf2f9d5d3e02,0x2d035d30ae962a7ea,0x4727fce0a68753e8dc,0x19d9ff1370bee715de,0x8d19f0f9a3d1de0634,0xde7478aea61f151b81,0xfa160846e1425c1688,0xbe4602d02775c687f6,0xf1e2869b9deed7e770,0xfa9b9d1c31b5e2e77d,0xb2dbce0a704049f266,0x2f8d0bb5b0]) (by decide+kernel)
def stopd8_67:=stops 40 [0x71fc014f95ea0a7cbf,0x7c705e97600e04af62,0x79ce8fe8b23f84ce82,0x4c176c523f84c801c7,0xa1572fc2640183bc2f,0xb0017a5784c805467a,0xbb0bdc2b2ec2f70a4b,0x4bb0bd39d2ec2f58ac,0xbd2ac2f51176a02f,0x2833d40ab97f85a3f8,0x2bd8b47fc2f1fc2640,0xc00ab95ec5e3f80477,0x17ec62f0bf14d2672b,0xe0099caf39f1fce7de,0x198ff8623f8a68f895,0x7c4af1f1305fe]
set_option maxHeartbeats 0 in
theorem stopl8_67:stopL8 stopd8_67:=stopg8 (stoph 155 2735 [0xcc3d3c181ee08a1e9e,0x69dbeeb66ea0f36219,0x98bb8296c2eb4a90e2,0xd80d503859ae8581d0,0xc723ae6f369aed4b62,0xc0e2a0bae06c8a6181,0xb0b451758e36264450,0xca7737d35dae6fea21,0x7ad1e83c3070595258,0x98e2e0cccf23bce367,0xfc14d6e0c0f643e8f2,0xe852c74bce061b5c3,0xf259f4b171c01c80f6,0xc8b21a7833c3802b8,0x3c114d0bac2fbd]) (by decide+kernel)
def stopd8_68:=stops 40 [0xdc7fc351fc534ab4af,0xe29a37e57802ad2bf0,0x305b8e1bf2dd8cde17,0x57801bf2bf0e47f1bf,0x3b1fd8d5e17e29a3ee,0x3bc00fb95e387dcb7c,0x3f4534c3c3bc53473c,0xf4bf5861e1fa3963c,0xbf6971fc734b97e3b,0xaef0ef1c61e1f61aaf,0x7f87e3f801cf0ef1c1,0x5e17e00c3c3bc5c5e1,0x95ec6e3f842bc2fc4e,0x2fd8ec7f6391fc0126,0x6aa8bfb016a5f85a98,0x5aae2fd405a97e1]
set_option maxHeartbeats 0 in
theorem stopl8_68:stopL8 stopd8_68:=stopg8 (stoph 126 2753 [0x90ebb0679941450b85,0x5887d2c5d2867a3a79,0xa6257d74e46e9aaa98,0x70b6dde1d55458714d,0x687015c1b01b0178a1,0xa1b30b8c58737b66cd,0x29a3c6e9eb97c5a62,0x43f4eae69cfac0a70f,0xc6176b6b75da1ec864,0xbdf2ddf62ab0752c14,0x14fff7cb1420ce8437,0x3419d0ce2a04783c89,0x223]) (by decide+kernel)
def stopd8_69:=stops 40 [0xa2ec7bcc176002d4af,0xfc00f795ec7a3f8f7a,0x24d517f6024cbf63f1,0x8bf093505b849a82fc,0x932bc24d116e126b,0x7f2bd1fd116ec823f8,0x613f81617ac863f804,0xe0072c3bd604093fa1,0x2c33c02c3077a098f,0xf8a5ac2f4395617f60,0x585f8058a8cf141585,0xa1619eb03b4bd0e7,0xe33c34d617e142b0bf,0x960a2b4625617a0162,0xfc35c354af16f0d52f,0x1aa1025fe80d52]
set_option maxHeartbeats 0 in
theorem stopl8_69:stopL8 stopd8_69:=stopg8 (stoph 245 2757 [0x3c0cd1e067445210f,0xdb3cbb1742f2ad0ab0,0xbacacc1e2b280bbba7,0x22805d6cbb6b2b345,0x8159a390f855905670,0x19ffbcc5678d712b3,0xc7feb95a22982f20ad,0x5101f2b4c07cad218e,0x8aca2c56a0302f200,0xf203d8ba178368cefe,0x2b3c159c39d32b5402,0x2b4c15a40ad000158,0x67e05583468179056a,0xf21f44ad618e2e2b50,0xb83cde04a0972b5807,0x1140ad81ef4ad711f0,0x3bfe56b82b385370,0x60ced9c56d02b6415b,0xd1ef9bbdcf12b6c15b,0xe56801c2b7044c1cac,0xd11afacadd1e75333f,0x52b7807e63406611ca,0x5c005578d39656f814,0xe56900c2b8015bc039,0x3302b84799a7a8d3f,0x5582b2845d2b881a,0xacb1e7132b8844ad3,0xe40571815d12628478,0xd0e2b940ae8d38f14a,0xd4056602b9415c8005,0x5ce0ae60ea6e262c4a,0xce0ad501e57482ba01,0x57756a142f2015ac00,0xad90c5541152b5507,0x97f35e57582ba815b8,0xceb159cbcdeb15d447,0x57605f]) (by decide+kernel)
def stopd8_70:=stops 40 [0x31ff1047f0038354ef,0xf470e597a00354afc4,0x417e2de1ae578e35b2,0x1b91c4f8dc8e2fc5bf,0xe3bc712893e38944bf,0xf1c5fe228e2fc00b78,0xd71012bc3bc404be66,0x788084097fa0404bf0,0x7e1ae1de57801c2027,0x71fc00e0ef3bf40779,0x5e800ef2bf1247fc4,0xe1af80afc060bb265c,0x7603bf004097fa3017,0xbfc4d1ff062595e00,0xcaf0180afc0b8bf518,0x38bf2650812fc99435,0xc8a]
set_option maxHeartbeats 0 in
theorem stopl8_70:stopL8 stopd8_70:=stopg8 (stoph 233 1399 [0xc012bac561bf72f437,0x7dcbebc30f3ac3e4ae,0x4a9e05768263ed8171,0xaf00295de3995dc391,0x20aee0579017995e20,0x5de1c5798343d2515e,0x40be7d92bd01b1f701,0x9814af61cc3c7c52bd,0x39aba30fae57b8e657,0x15f20af51e2be015ea,0x57902bc0732bac737,0x15f6192be87b97c7dd,0xf8a1c5c2ae57c02bd8,0x7d97657e02ba81b878,0x5e833cbe6f3ec97c9e,0xffb8ffa19029417e99,0xfd32bf004d97cafd11,0x8f30ececca6f257f02,0xd664aff1ee57e09c2f,0x4c8460c843f30fc1db,0x581025e416020b000,0xe58202a9400ac0b03,0xf07edbd72c140604e8,0xa1dae1960e29aa5830,0x96100aa604c208f814,0x202c0c130a0b0902c3,0xfa5828096100b0a058,0x30f5565f6debb82cc3,0x6160aa704bd01776ba,0xde46685c1747507c19,0x4056c025f078b0c01c,0xc0b5009f82c2c3bcb0,0x14a1c4bf0b65868357,0x6e1e3fe2c080]) (by decide+kernel)
def stopd8_71:=stops 40 [0x7e0099471de3b13cbf,0x91c5f8888e27c44471,0x8c986897a1d2389f0e,0x2ff406897e1ae1a257,0x8bf0038344ef0d1081,0x71932bc732397f8a23,0xe1933bc64c204bf0d,0x8e0d730758e16d2ec0,0xac7180813ec768307d,0x283dc707697e007183,0x38574bb003941ded87,0x71dedb413edb417e,0xf1c8971ee38314bf6c,0x3465d801cb8efd0b8b,0x1de882049fd0889f1c,0x32495e39174af00391,0x680d72bc7680d73bc7]
set_option maxHeartbeats 0 in
theorem stopl8_71:stopL8 stopd8_71:=stopg8 (stoph 191 2819 [0xe587016c2522b87d7,0x231962001800ae5878,0xb12058800600383962,0x280dc3962623fe6d28,0x2c5816260b150d9d16,0xc60162a0b0b1700628,0xb0d01932c5867dcdf2,0x80a5019b370cb1016c,0x361cb1902d2fa2c4c3,0xa0d6d16300b1405888,0xe98701bc45de1d5cb1,0x2c7023afb9ff2c6c47,0x14a2de32c747806f06,0x58c00e58f01658d870,0x1cc1cd87716400b1f0,0x5230d46c3c4b201afc,0x2e2a9b2c8818b210d7,0x47ac592057e55cb230,0xcb2719f2c984b572c9,0x964c0b280ae59280f2,0x4e2c3eef0e03785658,0xabe7c557f1646222fd,0xc1bc02f00158d458ba,0x8b16541de5948572c2,0x5c396561d2c04f0595,0x8e042cb43fe1716583,0x2cb80b87705d5f665,0x97001c02bebb6ae038,5]) (by decide+kernel)
def stopd8_72:=stops 40 [0x6b89095e3835c204ef,0x9dfa0204bf1cd325f8,0xe827c8bf417e3b4129,0x801da0efd02424f917,0xc8ffa082cbfc53d05f,0xcbd01a0afd04a657b4,0xc00e3bc71ae97a38a2,0x813fca2c7d28b1fc8b,0x204ef1c5f65f8e2fb0,0x24f89084097e6be38,0x7d8fe0070409de2421,0x9778aa3f801c242779,0x95e3062425b8d1890,0x1c28af0024257e2b89,0xce8cc17ef86f1cf8af,0x3f8016d30779864b2f,0x1d18ff8b2]
set_option maxHeartbeats 0 in
theorem stopl8_72:stopL8 stopd8_72:=stopg8 (stoph 269 2863 [0xbe8570294238f8757,0x2857371f145aa1d5b6,0x6247d2ae9574364e05,0x78f80380d73602784a,0xeb3a67d927cf97ecca,0xb4189e6fd930228383,0xea08bee7024095c3c3,0x6fb91b01370e2241e1,0x43e22b9420c1c44ca7,0x26e1d4c5e41370e023,0x3441a13bd5cd2c5eb8,0xc62ce93bc380de22a8,0xa2b9b6656e3e2c517e,0xc0a511fac368046877,0xf00ac0b14b2310dd15,0xa58046877a2b9b6c46,0xfab942068839d155b7,0x71808a1b582e3c40ef,0x1aa12d09b90755ddc0,0x16e00b122a90af2038,0xaa7f4de53835395422,0x3c719242484b491674,0x215ec011a03a3a2477,0x4d4ded1b8a518a5158,0x4444e5252544d89d12,0x252980468ac2a5aa22,0x2341320294074a5e92,0xc4c05d80290013080,0x6d560d5b5d7a942be0,0x3b7506d46553e55855,0x49752614a4d38b4e55,0x4a4a4b9911544c5149,0xb66efbf5d057509232,0xd60c1c657906294c3a,0x9e0f]) (by decide+kernel)
def stopd8_73:=stops 40 [0xfe005c4c1de005b4af,0xfc00b895f8ba3fe2d8,0x18cbfc61305fe2f982,0xa6cc17e00a74c1de63,0xef2fd305fa2f982fd,0xb2ff194334bf0019a6,0xfd2fd17c334bf0cd69,0xf800cd2bcbf47f0cd2,0x34982fc00fa95f8ce3,0x8ff8d63f9d4803077e,0x30e60ef30d3a5fabd,0x18769d2ff1b461cbf0,0x5305f801872bf1bc7f,0xf085305fb60060ef1a,0x61257981457803088e,0x495f8e63fe388fe2be,24]
set_option maxHeartbeats 0 in
theorem stopl8_73:stopL8 stopd8_73:=stopg8 (stoph 206 2896 [0x2537be9c86865c38f3,0x6174377d807223cd89,0xa294f494e22e2f32f8,0xec5c4d87d70e9f9bdb,0xdd323e741d25df0a57,0xff66743a4bd7a66cda,0x797802838b3538a538,0xfa6f5d48be741861cd,0xaeefa6300c83d323a1,0xe676c1fb4fc67434c6,0xe637c4585dc03e0d3d,0xa8e1163e9922182ee0,0x6f42e1558d3362c63d,0xc55cd99d8b85e42f01,0x1aa9c43ea7ed3773ee,0xb9eb98500ac44d8bea,0x4180d914c3ab100ac1,0x607c62b382c98ac16c,0xfa61d5338de1dd1062,0x974ab53a14e953ef46,0x3c137ce8bf91]) (by decide+kernel)
def stopd8_74:=stops 40 [0x347fc751fc57cabcaf,0xbfb074e5f802af2bd9,0xbb2bc2ed51776084c,0xb3a72ff1dc2ecbf15f,0xbf2131fc84c2ecbf0b,0xcaf0bb2f12bc2ed93c,0x86532fec32897e002e,0x3ec04297e2be5c257d,0x23f8af95095f600223,0x15f30b2bc015095f8f,0x814578030b2bf1ec7f,0xfc394a94beb08c257d,0xfb2a8fed3e3fb4faa2,0x5517a00394af0e5445,0x7299545b94baa2f71f,0xe3f91891a97c5cea8b,0x18f]
set_option maxHeartbeats 0 in
theorem stopl8_74:stopL8 stopd8_74:=stopg8 (stoph 170 2908 [0xff3add10cf27bdb73e,0xe7b9099c247e9ca148,0xf9b2fbe4021c067218,0xf4c14f63e86f07cfa5,0xd3b33747d3da692a33,0x37ab89faa47e540bb1,0xf7a1878f80438c7a8d,0x503e6e88e63b5e3061,0x680e7fe5860e79254e,0x2f2e0c0829c1254e42,0x34cffbb87d2ba21f3b,0xe415a01e98b253b21a,0xa9fcefb6e75d051ccc,0x50734b2218a9753c1d,0xd63849522cd56f5705,0x7ca60baebd75ebaf5]) (by decide+kernel)
def stopd8_75:=stops 40 [0x16e5e802312bd95c7f,0x4b6a12f5564097e8fa,0x545d8014b2bf20c7f1,0x7c851fc60c7d4b7127,0x832bc60d116e306a0b,0x504484b71a3545d801,0x5116ed463faa6a32fc,0xf105545f801412bc50,0xa8bf0c5545fb600a8c,0xf5428af00a9119e10a,0xbf0e70ed2fd18c39cb,0x3a83bc39d117ea0dac,0x7e0039caf36b1fc007,0x77b6502727b87689c9,0xa298ff90e3f8050272,0x4976a1964bf0027257,0x1464]
set_option maxHeartbeats 0 in
theorem stopl8_75:stopL8 stopd8_75:=stopg8 (stoph 170 2929 [0x76524d98866b8614d7,0x25b4a1c50bac19ae5d,0xaec8af6f0c5b4b0f5d,0x567aeabbef3aea8e4b,0x92d48ae683e831450c,0x1d4e0fa88acebe2c43,0x706074f78b4f5fd795,0xfb45878d918fff319c,0x8ea0e2dd52cd65b4cf,0x258faec53c09512da2,0xfc8e477d0c025404dc,0x7986eabe77db38302a,0x1a1713746a2786b8d4,0xb0f9747f245d03ac0e,0xbae30a9f44fd06506,0xb3805c14d0e143030a,0x5f0095080a68266f88,9]) (by decide+kernel)
def stopd8_76:=stops 40 [0x1da57b60ed2ff22c7f,0xa57b61272fd6847f00,0x852fc009395e24f91,0xe0142233db28446ba8,0x823fa81052fd40d297,0xbed83049f6c01419e1,0x1825bb623350678608,0xa52bd40a2bc3047750,0x4afc911ff23c7f2331,0x9263f9198f995e0069,0x7f2331052bc00f995f,0x414af105c972bf254,0x4662ba57919a3395e0,0xc28af002ba57e4c8fe,0xf97f85097ed9194af6,0xb085095e18a1425]
set_option maxHeartbeats 0 in
theorem stopl8_76:stopL8 stopd8_76:=stopg8 (stoph 245 2023 [0xc09102ac075f8faaeb,0x175b992abdb1702084,0xcb8214d5e5b3141a50,0xe249080fb992683cc7,0x82e0c16f61dccb8201,0xa5c20e7d296f81c5c1,0x51c5daf2fdfe99daff,0x87141829e2cc84d1e9,0xcc4b8512f5cb230556,0x97040b8606f717083d,0xc407625c3875c5c288,0x71128c0465fbcb8905,0xb05bf0f38ce97140b8,0xe0b8e05c682e3078b8,0x607321380572e40171,0x7e9062e0016fa220b,0xa0d05c080f2488109c,0xe447a2cbe5452e1838,0x5c9026e142e09b4ed2,0xbc730fc1dbd614b840,0x4e02e4c13213c1a103,0x8b542e03f417281c0,0x2c2f401f06cdc5ca0,0x172a09970e8dbc06a,0x8862d8514b960e025,0x8c6964a0b970ea64b4,0x5c90250c324c3e3eb,0x951e941c099a14cb93,0x18172e0b7714c3e5cb,0x32e581728014a16f2e,0xf204782e6417301d73,0x43f284ea0b9a0675c2,0xd2e1fb909d83ae179f,1]) (by decide+kernel)
def stopd8_77:=stops 40 [0x1445f9d08fe742b8bf,0x8628b197e00284af0a,0x3a3fe4d8fe2c22c657,0xf0d32ff2fc00b195f9,0xa5fa34ae2fc584bfca,0x5c7f8b086295e1a618,0x6297e602b8bf0c5665,0xe508fe18a6025fe4f8,0x2bc315117e18a6c257,0x518fe2c21a657800c5,0x17e0034caf0d3445fe,0x895c5f842ae2fc3051,0xb70c1444f8044b8cf1,0x715e10a8971ee18288,0x12b447789592f97c29,0x52f8009595f94a3f80,0x68c214bf08530]
set_option maxHeartbeats 0 in
theorem stopl8_77:stopL8 stopd8_77:=stopg8 (stoph 253 2969 [0xbdb321f2aa011e33dd,0xc9c17361d0d1f9d2da,0x363cc2781e2e704591,0x3a18aa7f2a2e0c65c3,0x3749b8574b9c05ad17,0xd8f17dcb82791ee65c,0x73c1c2842ed4509a4f,0x71e65cb9f1174b6629,0xe2e7c0791c023c3aeb,0x88a2cba00e87176bcb,0xf74d0dd09c845c0590,0x6caafa68a5d000f281,0xa2060d52e844b74356,0x8827fa2f50b95d64cb,0xf43f197769546c552e,0xa5f49af44587c1dbd7,0x54574658a5d1805283,0x7be5c78a0d28d7b76,0x4a1cc554438c6852e9,0x5d3073a5d200e5ad17,0x9460a700f283938762,0x98391d7fd015c174e1,0x174e39ca2e9021622e,0xba91ea6e9750390174,0x1e905287a1ee2ea418,0x634baa05d282e8c7a,0xa6519909e8039a0bab,0xa402e86369fea76235,0x1dbd6704bac05d40e,0x684f33821e975cc27c,0x23cbac05d]) (by decide+kernel)
def stopd8_78:=stops 25 [0xfe0021511de72a88bf,0xf4004295e72a3fe538,0x117d95288be6a50ff2,0x12d4e5ee56a22ef2ad,0xc47f0031257e578fe3,0xa57a21457801a32bf2,0x510a95e4fe28af144a,0x4af1e51457a288a2bc,0xc98a2bc50f395e285d,0x42e28af14456579]
set_option maxHeartbeats 0 in
theorem stopl8_78:stopL8 stopd8_78:=stopg8 (stoph 173 2947 [0x94355c9e8fea03588f,0xac4bc6154aa9fa0358,0xeb80612eb8630bb501,0x40317003d805381ae2,0x5d78053818dfccd0b4,0xbb005d380cbc304ce,0x360b90fbdb06171760,0x89b83da7a2ebc175a2,0x5408c1e9750171aa9e,0x4b008cc38bb205d88,0xd3bf46fa8a8984bb30,0x3c77f1e97660baa04e,0x3d5c28bb505da0cb69,0x16f7176e0bb60a80f4,0xa99cb293c7800ecbb8,0x1cbb91e977009ca77,0xf02155be8997760bba,0xb4c03fb87d6575ca50,0xf70eacaab93a1e080,0x83adea80e20bbd05de,0xca776b29ae4a8d12ef,0x17800bbf05df026e9d,0x5e08f7d02e02db4b75,0xccd3adea81080bc20,0xf50d13052817860096,0x305d5826a9daa76e8d,0x45723462f1417880bc,0xf56ba5b280cf01f9]) (by decide+kernel)
def stop_d_8:=((((((stopd8_0 ++ stopd8_1) ++ (stopd8_2 ++ stopd8_3)) ++ ((stopd8_4 ++ stopd8_5) ++ (stopd8_6 ++ (stopd8_7 ++ stopd8_8)))) ++ (((stopd8_9 ++ stopd8_10) ++ (stopd8_11 ++ (stopd8_12 ++ stopd8_13))) ++ ((stopd8_14 ++ stopd8_15) ++ (stopd8_16 ++ (stopd8_17 ++ stopd8_18))))) ++ ((((stopd8_19 ++ stopd8_20) ++ (stopd8_21 ++ (stopd8_22 ++ stopd8_23))) ++ ((stopd8_24 ++ stopd8_25) ++ (stopd8_26 ++ (stopd8_27 ++ stopd8_28)))) ++ (((stopd8_29 ++ stopd8_30) ++ (stopd8_31 ++ (stopd8_32 ++ stopd8_33))) ++ ((stopd8_34 ++ stopd8_35) ++ (stopd8_36 ++ (stopd8_37 ++ stopd8_38)))))) ++ (((((stopd8_39 ++ stopd8_40) ++ (stopd8_41 ++ (stopd8_42 ++ stopd8_43))) ++ ((stopd8_44 ++ stopd8_45) ++ (stopd8_46 ++ (stopd8_47 ++ stopd8_48)))) ++ (((stopd8_49 ++ stopd8_50) ++ (stopd8_51 ++ (stopd8_52 ++ stopd8_53))) ++ ((stopd8_54 ++ stopd8_55) ++ (stopd8_56 ++ (stopd8_57 ++ stopd8_58))))) ++ ((((stopd8_59 ++ stopd8_60) ++ (stopd8_61 ++ (stopd8_62 ++ stopd8_63))) ++ ((stopd8_64 ++ stopd8_65) ++ (stopd8_66 ++ (stopd8_67 ++ stopd8_68)))) ++ (((stopd8_69 ++ stopd8_70) ++ (stopd8_71 ++ (stopd8_72 ++ stopd8_73))) ++ ((stopd8_74 ++ stopd8_75) ++ (stopd8_76 ++ (stopd8_77 ++ stopd8_78)))))))
theorem stop_l_8:stopL8 stop_d_8:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_0 stopl8_1) (LevelN_append stopl8_2 stopl8_3)) (LevelN_append (LevelN_append stopl8_4 stopl8_5) (LevelN_append stopl8_6 (LevelN_append stopl8_7 stopl8_8)))) (LevelN_append (LevelN_append (LevelN_append stopl8_9 stopl8_10) (LevelN_append stopl8_11 (LevelN_append stopl8_12 stopl8_13))) (LevelN_append (LevelN_append stopl8_14 stopl8_15) (LevelN_append stopl8_16 (LevelN_append stopl8_17 stopl8_18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_19 stopl8_20) (LevelN_append stopl8_21 (LevelN_append stopl8_22 stopl8_23))) (LevelN_append (LevelN_append stopl8_24 stopl8_25) (LevelN_append stopl8_26 (LevelN_append stopl8_27 stopl8_28)))) (LevelN_append (LevelN_append (LevelN_append stopl8_29 stopl8_30) (LevelN_append stopl8_31 (LevelN_append stopl8_32 stopl8_33))) (LevelN_append (LevelN_append stopl8_34 stopl8_35) (LevelN_append stopl8_36 (LevelN_append stopl8_37 stopl8_38)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_39 stopl8_40) (LevelN_append stopl8_41 (LevelN_append stopl8_42 stopl8_43))) (LevelN_append (LevelN_append stopl8_44 stopl8_45) (LevelN_append stopl8_46 (LevelN_append stopl8_47 stopl8_48)))) (LevelN_append (LevelN_append (LevelN_append stopl8_49 stopl8_50) (LevelN_append stopl8_51 (LevelN_append stopl8_52 stopl8_53))) (LevelN_append (LevelN_append stopl8_54 stopl8_55) (LevelN_append stopl8_56 (LevelN_append stopl8_57 stopl8_58))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_59 stopl8_60) (LevelN_append stopl8_61 (LevelN_append stopl8_62 stopl8_63))) (LevelN_append (LevelN_append stopl8_64 stopl8_65) (LevelN_append stopl8_66 (LevelN_append stopl8_67 stopl8_68)))) (LevelN_append (LevelN_append (LevelN_append stopl8_69 stopl8_70) (LevelN_append stopl8_71 (LevelN_append stopl8_72 stopl8_73))) (LevelN_append (LevelN_append stopl8_74 stopl8_75) (LevelN_append stopl8_76 (LevelN_append stopl8_77 stopl8_78)))))))
def stop_x_8:=toC16 stop_d_8
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_8:3145=stop_d_8.length:=by decide+kernel
abbrev stopL9:=LevelN true stop_T 9
theorem stopg9 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 8 491 491 3145 0x7ffffffff 0x800000000 (ofL [0x800000001,0x200000000400,0x80000000100000,0x40000000,0x10000000020,0x4000000008000,0x2000000,0x800000001,0x200000000400,0x80000000100000,0x40000000,0x10000000020,0x4000000008000,0x2000000,0x800000001,0x200000000400,0x100000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_8 Wp hs=true):stopL9 Wp:=levelStep_fast (nl:=3145) (nx:=stop_x_8) hs stop_cfg stop_l_8 stop_n_8 rfl h
def stopd9_0:=stops 40 [0x2690bf4970bd4970bf,0xa358fe28e3f8898fe2,0x2fc6547fd83fec485f,0x5f8e98fe2363fa411b,0xbf6631fc2b47f0ad48,0x2fc23d217be07f49e0,0x2fd2402fcb242fc124,0x2fd21e2fd2382fd024,0x2fc6242bd2122fe224,0x2fc7242fd23c2fc424,0x2fd22a2fec242fd218,0x2fd22e2fdb242fd424,0xf0208f2f80242bd222,0x8f605]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_0:stopL9 stopd9_0:=stopg9 (stoph 753 491 [0x36b70fd0a5ba789dad,0xd213b7e9968156d474,0xdfdad08b27f7ca42bb,0x16fd258494a456d968,0xa2754747a13141d13,0xd7d426dfda8e8a37f6,0xa34551d10e936e8281,0x5294a5a8a4c4264925,0x2526cd25ad4be929b0,0x21fd4144b9290a2519,0x3be9129f529a38e8ab,0xd14a4280d4a9677656,0x41e832a34722135686,0xbea296445682894689,0x4e0a890a14c7d24d55,0x2f64e8aa7d74a0c422,0x9f0b9f489304890a50,0xbb65486fd2253f670a,0x232f4139683a62964e,0x3a28a10509aae0f14b,0xb08299ea4b1922a8fd,0x509b5f4589394e2ce5,0x70922a156d90290fbf,0x5f113d082c9523b24c,0x106d6a3a960a25294a,0x50a13b76fd2df9e76f,0x9792c84fe752fc5259,0xe7749582860bd64a4a,0x352051df6de4934405,0x13b53f9dde49ea06d0,0x8a5664852b6d9bf4f2,0x2b6682821a7d942c6e,0xbf410d0288c9d94791,0x1a727e558bb12554b2,0x5512d4adb93f508d5a,0x494e2aa590ba910b44,0x444fd5bc234989993a,0xe851294cefd233b2d3,0x17884eb45e895b3ed5,0xcd253942b70a34b2b2,0x52cc4d07d0d29edc30,0xa775e2fc56f0e52235,0x94151fe87ea7149af2,0x2499d09fa0dd2fa4df,0x5985d44861eab745e5,0x8b274dba5aada25652,0x9911544d537e89668e,0x7653caa97bcc4c5d47,0x2e8b92b6a33e4dfdb6,0xfecc6520b27f6adbf6,0x6ead7d25489a266a56,0x324adb6e52e2ce83ec,0x63f72188dfdba25d7a,0x8a1b46948eed24e13a,0xdfb625bab62d68bda4,0xa5a95bfb5afa427204,0xf9169dafa226952568,0x56fdf1afa464aac26f,0xba0a253195d6c2929c,0x9d774274688ea26a88,0x824b3a34a091fa84d5,0x148388cee9d3d149c9,0x4c4b5ba0a8e0d22f18,0xb489cf0baf750646a4,0x53120b6447ea6c9712,0x7c9e50a47de9e2afc7,0x9174fc513f455d4a28,0xc4fc539227287ef967,0xaaa40bf549204cf3e6,0xa9ddef34a9e8a67b24,0x2251c74187a265b86e,0xc0a3268cea34a85f7f,0x95a896a27a8a4a2b28,0x5dcbf13888a226890a,0xd91c758483f19642ec,0x7f30a814ad554ab906,0x789212c26c492b507f,0xa243dad08e2e1122a4,0x318b2f34dad4c7e779,1]) (by decide+kernel)
def stopd9_1:=stops 40 [0xa2fc23c817e11e50bf,0xfcb8c7f08f345f847c,0xc7f1971fc8ec7f6671,0xf08f305f8e08f2fc6e,0x8f2fc23d517f6023cb,0xe11eb8bf6c11e5fa80,0xe03f8008f2bc23d117,0x8fe8de3f8518ffc07b,0x417f72417a1e23f92b,0x417f21817c0a417c0a,0x417e82417f02417e5a,0x417f20c17e3a417ee2,0x417ea2417f21517f62,0x121117f21717eda]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_1:stopL9 stopd9_1:=stopg9 (stoph 518 729 [0xa4332d728e9fdcd254,0xd8a8198e9290cd75e4,0xe4e691b6cc85d65e29,0x968e4b70da298c5d52,0x1239175a8c476dec14,0x36e8bbd4b4edec608e,0x1bc174b73481142f58,0x45d0544d9e1a0e8989,0xd6e1e70a8a6dc36722,0x22b24a4d91f2484a0a,0x7cd95a4cdc7fc39c2b,0xb9d913841d2d17505c,0x7cd99ab2763feee6c8,0xf3f1ff3c41f94b1f2d,0x4e54e7cfca4292d175,0x3be51c1f75db39564f,0x9636440bd1707fcced,0x39f689aa0f9de80740,0x2120e6a82584c49a17,0x2739b889233d4688f1,0x3fa4f3515052df1bdf,0x217cb6dd19ea8e8a26,0x8294a52992a9356d25,0x92d6d225292856b74d,0x4cb475a96f286d144b,0xa0e914a6dece0a45b7,0x315e487889b206deb0,0xc144a536c9341d24c9,0x6137f68256851d376a,0x8d484e960fe783bb75,0x6c97937e1ed4f2630c,0xfa44e369e91db34852,0x55a39271a226c5686e,0x9a934e70bc03907670,0x852c74bd6b53b90563,0xca424e76eba290564f,0x8271d0657a4274358d,0x42427b5e9dbaecad24,0x951077fd2815b7bd5,0xa5a9b6196aad4ec467,0x4bc83c6d137e94e968,0xe115a26fd2feaf7642,0x51e5a84fcd92d73ff2,0x8af137e9b5a24b4331,0x2a1ab04ae6c1dff971,0xf1514a31452d013c52,0xadaac5aa9107c9eced,0x9a6929d11a5a989393,0x56f7105b39d487c3e1,0x14ba8e83e4f36d24a9,0x8f10aeac274b2c8eac,0xa4125b2b5253d35670,0x1d05cb510a616ff64,0x1693d2]) (by decide+kernel)
def stopd9_2:=stops 40 [0xf2931fc8dc7f0120af,0xe20e3f883dc2fd1c47,0xc5ec7f17bb85f9518f,0x9818fe60770bf19f1f,0x2691fc9a6e17f9663f,0x9570bfb840bf2970bf,0x8970bfb878bfb868bf,0x1170bf1970afb848bf,0xb860bf1d70bfb8f0bf,0x5170bfb8a8bfb170bf,0xb888bfb8b8bf6d70bf,0x450bf04c0bb0170af,0x440be0440bf2c08be,0x528bf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_2:stopL9 stopd9_2:=stopg9 (stoph 570 786 [0x66003863e1297a0f,0xc01a58706f020aa0cd,0x5c35a01ac00d400434,0x786be20aa0d7406b82,0x5506d0036401e02e03,0xde45b6086ec037110,0xe886f615e61bd0261,0xe0dfd837d08c5d437c,0xda1bf87077743d4437,0x807023cef30e007ae,0x870803830e8bd3560e,0x182bf46c1c28e68fde,0x7b2838801c380da50e,0xc07141daa0e247386d,0x37b01c680e30330e2,0xc880e40071e2d2871c,0xd5459560e4c07241c1,0x77d0e543bc3940e76e,0x72e3dcd9daa0e583b,0xe0e643d75686d10e60,0xe80e70073625d839a0,0x40740039f01cf0461c,0x221d180e8840f560e8,0x1d28f69dd7ba9d8748,0x46937baac1d30f7376,0x2e74e261d380d9dd0d,0xa01d48476b657a0ea0,0x9deacb9d070eac443a,0x9bb77a9f743ba21d60,0xd68f3db56d82693b3b,0xdd41c900eb84437c01,0x403b101d800ebc63b3,0x98768396841d98f076,0x76e397241db00ed47b,0xc6d0d4ec56046d9790,0x583c61d380de4721b6,0x30ee05a21c38542f65,0x7743ca877202f5d58,0x93550d56861cd80e20,0x2038401c00f437a16e,0xc383a501ce00e54071,0xeec73b749aa86a0eb,0x432bd5bd0ef4321de0,0x170ea03839d01c505,0x1a9d16dc3be08ec1d8,0xc05edab783f53dbbba,0x38b1ea1a9dba8d50ef,0xf80e304a1d887073c0,0x3a1ab90f0006f62c1c,0x87861db0784050f047,0x4438d0df878805e558,0x42a1de0b5a1d900ea4,0xe6d0f183bdcb7f60f1,0x7c01e3816dce86af4d,0xb4b15d3acdbcb7fac3,0xbd1edb8c5dcae21e40,0xe3c0a1e48f13e43,0xcebba1a8d0f283ac1d,0x86a77cfa1e60707962,0x3458d0fc439012057a,0x8f793943ce01c900f,0x92d061e1e7865c2e1c,0x140704037d1cc3d314,0xe60072c039301c300e,0x661de0e9850d41d080,0x3b61cc34c01e92d07,0x1e100f4050d4c876e,0x6f60bb0f3c079203c5,0xe87a61df07a403d11,0xe561ea8961ea0b4054,0x8c3d801eb8b043d61,0x53b5e0f6c07b403d9,0xd0f7c583de01ee80f7,0x43e216f07c21d87c02,0x1f18a7e75d80a803c,0x3e512d9dafee843e4,0xfa407d003e701f87cc,0x1f580fa8069fa47e0,0xfe1f6874202a0b43ec,0x80015007de03ee01b2,0x987e61987e403f101f,0x87ec03f50c6d07e82,0x41fc07717405401fb8,0x7f63de1fd00fe431b,0xff807fa03fc0286bff,0x149d08000d0ffc230]) (by decide+kernel)
def stopd9_3:=stops 40 [0x468be0468bf4008be,0x7a187f0418bf0478bb,0x62f41562fc30fa0831,0x6045f82885fd61f415,0x2185782d45f82245fa,0xf0bf099045f82105f8,0xe8bf1c08bb04b0bf04,0x82f45f8b78fee87f04,0x2fc15e2bc73c7ff43f,0xba17e8e63ff61fc176,0xf5008bf2351ffa0fe0,0xf0488bf04b8bf6c08b,0xeb47f0008a]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_3:stopL9 stopd9_3:=stopg9 (stoph 1056 1025 [0x9d0e9b5a9e4bb4ba96,0xdba9dbd0a96fabf44f,0x96a782e43511a2421d,0xb25fd48a093e05257e,0xf48ed1214a5294a6bf,0xb748ead6863d129f61,0x9a17380544a5b38149,0xa6afa40e94962444bc,0x15023c2adb25294a65,0xac9f23b0e9552e8513,0xd93c97689752d2e460,0x756b5bf4f9d4fd9494,0x92b64ef99103483521,0xbf4b93fad0744a63ec,0x5bf4a7ffa4efd29b51,0x84e4950bf123f5644a,0x3404a6c9e4bb4ba034,0x6a4b2931a6fd3e7520,0xfa53b8880a764c558a,0xb00d211294a406809d,0x99a783bb751bf606ad,0x51f92ed1d8856cadc4,0x6125806909e4c7e152,0xec8a6a4f23bb51d6fe,0x8ab5ba7cea7cca4a6d,0x1a412145153b2ea8c,0x3f91156a59d44a7d0a,0x5e80ac13cad2d1497,0x4c40840aa2bb6dc3f9,0x9658c88ea2b295da14,0x3de6bfba4b249e2964,0xe4df283abb67f2744e,0x5d888ba9fdd4d9029,0xcfef4f9205b0b5129c,0x4a92153f947460d3a,0xf4605b04b76a56e02f,0x4a40b6003884171767,0x9e0eed5a6d4b3a84e9,0xd36e206784d8457d5a,0xf4a3ea903ae76cc741,0x892c68d0a34e0a3b28,0xf5c0889ae244551454,0xf41cd4244b0ade392a,0xa89b278289725294a0,0xfd483521948ad0ff6a,0x1414a98747151a7951,0x203a56925d4a6c844d,0x444514345d50ff6812,0x8f50ffe0244182b7be,0x156f91d8c067094a52,0x9d87476c8df71a9b12,0x43f6f4ea6ce147f4b7,0xe8db725a9532690aab,0x44a436b7baa72245ed,0x2a359a31fc381d21d,0x8fa69292768b8a38e9,0x41ecdd547348ec6074,0xf51d348452428b5257,0x8e0a47a580ba913145,0x51e91477f0f976b4dc,0x5a7b9a4e610280227b,0xce80540eb8d564a49d,0x5113451d193496cb3,0x9651a8917949412564,0x6aba91314b27805415,0xea482ad10aff2ba55,0x4989714624b4e8a5fd,0xded4d912e02801723e,0x7602a0b33f322944ee,0x25c9022c0700bc79d,0x33f22b886d3969d015,0x111f45951b152d03ab,0x792086847664bcd8a7,0x21a2c969a94101502,0x4f0810d150a9d91cea,0x588a6dec895602a05e,0x7a095923feac8e0e04,0xff48852834f2559169,0x4e514d45fd1cb4ec39,0x1292d2f412e644353a,0xff593ceb9370e10116,0xa39aad3d2900a50aab,0xaecde858dd276a9cc0,0x9d8749d87204eb9310,0x8202a816c8a740b003,0x3499d58d54695fa446,0x11214969bb54e7fd22,0x74cc4f440b0170ba,0x77822369db27c9602c,0xfc08b01d23ceded4bb,0xf0a0eedd4015425bea,0x9519547852134a6559,0x930237e11234e94f45,0x5c1f57ee82241c6093,0xad6a5070448452bf4b,0x2a26eabf57696ba7e6,0x4a6dec80890ea5f489,0x247402a80eec08b091,0xb3a9eda441553ba885,0x8c8a392a5809e124a4,0x5a20278457bc92d2ba,0x7fac714217880ec15a,0x473d22b42acb56f27b,0x2716d405401a58d197,0xfeaec80a8072226451,0x4724b4b52ce82a003e,0x28eca16580ebc1ddab,0x44e4c5135596d41f34,0x2665bfa5a4e526c813,0xa66e823a0d4a6c8ead,0xd290ca48eb7f4da95a,0xbea30e9e2a3628e6a3,0x362e93e3047410154c,0x8456ec608e801d0282,0xca852a8faf5df408e,0x5e2980a61a991a0fce,0x90ca48e936a566969a,0x3e9e2a0f3628e6a3d2,0x97a2b28b6a2fa8c3a3,0x94b264aac16c242428,0x892b098136276504a2,0x3687b3b3c264609c9,0x1054f509a3b9c5]) (by decide+kernel)
def stopd9_4:=stops 40 [0xfc4047f26d1fca6c7f,0x47f2231fca947f2e91,0x40be2cc0be2a71ff2d,0xc0bf6068be40c0be60,0xc0bf6048bf4cc0bf88,0xc0bf10c0bf18c0afd4,0x17eb1817ec1e17e132,0x17ec1717ed9817ea18,0x17e50817c01815ec11,0xe13e3f9409f2fc324a,0x1ec20fe10a17610a17,0x47f2900b7282865d84,0x96e3fce1fe7142fd1d,1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_4:stopL9 stopd9_4:=stopg9 (stoph 598 1389 [0x94695fd1d1028025a1,0x96851c9a8454f3b52c,0x44d34707022c580540,0x462a26d887b26a02a0,0xa134b450055096852e,0x3a46d4e6e4a6c14171,0xc08b114afd2d081160,0xa74da81ec1713afec1,0x454f3b636414314e69,0x1015025ad080a813a8,0x5d3cd329a2b26a89a7,0xabfb25a1afc289b53,0x534490b5b053ae9266,0x4b6e5b4e90b9ec1b52,0x7f4159e7fb05054087,0x4e5a86d6a1023c49ca,0xece83a4a8d050e1b63,0x5274500a293c7528ad,0x23a4f1d5a809dcd713,0x447641428ca6f09118,0x8524918fef3d5aadbd,0x2c8e17181781c93e28,0x8c11e24643fbd35685,0x7cb40bc01d28e5aa44,0x6511dad08a82e31fc5,0xe0b70968c7fb045087,0xdc09a1266194e2b7d0,0xfe1ed0db1b8986d682,0x676b60d52950536568,0x8a82e3d6b09a5a5483,0xa1f54b065843b2960,0x776ff2b3eff60b335d,0x7f3f0e821d193e5ef1,0x86520a715327caac90,0x4f954d7576d2f273e2,0x99152304648f126256,0x1b708e26360b188448,0x46d4824e0292d134d3,0xa6a6669080ea09cbb2,0x258112aa429272ed6,0xded8a7a80960b05353,0x14ab055051c9e824e2,0xfff0b91d20a2412709,0x8901d42ffed132d315,0x65a262bf9623c49082,0xa58122ff10d582894a,0x280257a6287cad8f4,0x47a43a257f3c2a3d29,0xe38a966b33a0a26297,0xa0095e94a5318e495f,0x17f4a5295fd09a4a40,0xade294a6334ad08140,0x8c11c110e89b429e4d,0xee6bc529a568b19053,0x234499258a08e00c48,0xcef040750899761719,0xe9ae96a4187098a75e,0xc443a26d0830e03a6f,0x2e272f5c2e022]) (by decide+kernel)
def stopd9_5:=stops 40 [0x6e58a17f687f2968bf,0x7e80a17e58a17c58a1,0xca1e2fc20ca17e51c1,0xc6142bca122fd3142f,0x4785f84c942fc4142f,0x8285f8e285f94585f9,0x4445fb6285f94545fd,0x6205b96205f8028579,0x6345f96945f96805f1,0x10bf2c78bf2c1065f9,0xa8bf2c48bf4c58bf2d,0xe5f8598fe582ccbf2d,0xbf2c20bf2c30af2c44,0x59e17e13258]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_5:stopL9 stopd9_5:=stopg9 (stoph 771 1587 [0x3b00c8e30118187081,0x98e294d2b454e18cb0,0x9241864812c0ec019b,0x26808c98064b032501,0x524327819385b58ac3,0x25da9fa831dfdc3280,0x806530329019340ca2,0xa00656032a81950023,0x659094ac32c0195c0c,0x32d81968721194478,0xcbe065e032e8b0465c,0x3308484f0a23300f0,0x19940cc8066314c662,0xa40cd00667033300cb,0x347b9a3296a127dd19,0x6336030cd602335019,0x6f0337074075033684,0x819c007dcd11532e46,0xafeeca3c67208fc338,0xa25d38c76098ce62d0,0x58cec0675033a0080e,0xe00cee355fe5ae5686,0xc631e0d57f745eb319,0x85fd9fb19e80cf217f,0xc7a067c169d26c433d,0x1d44698cfa25aff688,0x1a040d00067f033f00,0x84d486830341067b4b,0xd4def19480c7c27f3,0x40c007500398d44342,0x4a364d0a194b2a4568,0x390b00861181f30bcc,0x197817cb5432981920,0x4670033589cd643318,0xd0c06790342801d40,0x43510d120688111a1c,0x1a300d16068a060815,0x1432965ed72c243468,0x307fcc018818946c9a,0x63f0e4170284015c2,0xb543470b2319500c92,0x39ac8664032f801884,0x2006981a3c0ce20dcf,0xa48138d22069012c06,0x3a81a50027c2234981,0x180cf4006208c0a100,0xb81a580d1e0c34a81a,0x6981687d69b268434,0x4d01a644b5fec28d2a,0xc53983e034c0407503,0xf16f05d84bc34e01a6,0x698472c5b0142068,0xf40961a89180ea069d,0x8cc3128d1332865eed,0xc940ce4a7034c1a029,0x8f6ceb219942319540,0x34f01a3c180d30343,0xda58d42023500b469f,0x769a2664050801d473,0x8c0d440d4c69e02ee2,0x80c822365fd23a8f1a,0x980d4a06a4003a8195,0xc383ed57f64550a51a,0x7f46354030d10391a9,0x86aa0196101d40d521,0x5b6d6235601aac4ab0,0x1a242fe2e2afec4a99,0x256435681a880a34b0,0x51ab80ca03d1016014,0x58001d40d5e23a93d8,0x5ddbf932544cf6963,0xa88235888ea6f78ccc,0x457083f21040e00731,0xc4a244a4a014a22fa,0x4c01d4010c27221f3,0x3258190c38639031c,0x56b34119600cae064c,0x903300197017cb1540,0xc80cda0075139a8866,0xa100d00067b033b019,0x1a7c0d340697035901,0x81ab40d5206a603518,0x38d832fa9c46b10357,0x8d6a06b40359800bc2,0x786b7035b0e603900,0x35d01ae400e42361ae,0x6bd02846bc028d763c,0x90b6c35f0f580720ec,0x81b00538a35f8e603,0xc312bd17f68d842c36,0x111b180d8a06c418c6,0x2c36501b240d9006c7,0x14f6827a06cc168d96,0x678f0d9c1d80e406cd,0x1e00bc5b8598da02c3,0x500da62dc6d208c6d1,0x41d8dae06d6036a81b,0xd01b6453ca36c0f00e,0xb740db82de1b6c5a36,0x11608dc006df036f01,0x7300827a223610f46e,0x1b2c586e30e1b887a0,0x1b9401cc06e403690,0xdd206e814c6e70373,0x7301bb00637581ba8,0xdc2c3768f00e400e60,0xec6f103780a71bbc0d,0xd80cc6065e04fd4ad4,0x4398d720086035c81a,0x36e01b90331bc800e,0xbcc5b8ddc2a1ab46e5,0xb001cc3237a056a8d1,0xbc37b870dec06f5035,0x5b819900cbe09ea956,0xf0191ae8015c06ba03,0xd80fdd1be80df2358d,0xa06e2036d8f46fc037,0x40e0006ff037f0b0df,0x6061001c80e040d1c0,0xb8dde2d1b980dba3d6,0xc28556818406f306d,0x7040ef1adc0154191c,0xe1c3830171c1401840,0xf5870a038481c200e0,0xd1c380e1a070c03858,0x2ce745030879d80e42,0xfc6650039005bc0e1e,0x2580a1f82de0db7d0,0x1c3880]) (by decide+kernel)
def stopd9_6:=stops 40 [0x2c60bf1c58bf2cb0bf,0xcb2a2fec162fc5447f,0xcb2e2fdb162fcb282f,0x13a3f9609d2fcb222f,0x7f983f96985fe5c8fe,0xfb3a902fc0162bcc14,0x84902fc8a47f229205,0xc1205f92f8fe2123f8,0xa40bf66d1fc7047f1,0x205bc0205f8c28fe3,0x8205fa0205fc0205f4,0x40bf3c40bf083205fb,0x40bf2440bf4c40bf88,0x1840afd4]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_6:stopL9 stopd9_6:=stopg9 (stoph 526 1809 [0x5123030800e41da5ad,0x4a81ec99852385c5b5,0xa08a0a803904f30150,0x72730c6db25644ca02,0x54d52305324a0a9d92,0x603907272cd399ad8a,0x3f366d7052a59305d,0x1e25a4e0a792465e53,0x604a0393d64b85d25f,0xc83b8a4a8ebb01c81b,0xdd016696343ef48501,0x2f0698744ee805e00,0x671512f18b564b905c,0x8edde489dd15393b3,0x2c6efc1f4469d58277,0x101ea1c125b2cac966,0x40f449921523247894,0x759365c9cf01ea0209,0x54f01b8103daded4bb,0xfccda01c81a07a874,0x1b39081a5c4ee29562,0xed5827801e206e84da,0xf044251bb4cfd6ab5e,0x64c5f2c65acb81742,0x7784b6c9b878911302,0x769ec70c9de07a8760,0x3435abd73f7ebc13c8,0x441d10d46951b746fd,0xbb17a26480a0218101,0xf9e56cb09652d85c8,0x2544cc90072128ba5a,0x9821e8f142541d0924,0xd7999f8408c1109403,0x8769824c02ec70f1b1,0xf360a3b4c36a242039,0xcd1c1fa024c0138114,0x3b60a4be824c139d2,0x7396a4054166614015,0x6716015020520b384a,0x4c40250136852e7501,0xf93c82621d0a71a530,0x815b6d3a1080e6121f,0x114da80cb04cbaf673,0xe9c1c0dd09b421c0dc,0x28533d121fba50d3dc,0x11324809884da9092d,0x48104c420ba55d80ef,0x4f928955828ec3ca2b,0x4e8525a52ed99a2351,0x12a74203984f93ca15,0x20398952d0a793ca05,0xa4e529d14b08ad0a24,0x704e007df04ad474ae,0x80e61202a040d3aa2e,0x2525e54e315adc2890,0xa4480e602e9954890a,0x15a113801cc00ea1ca,0x40390376a19a8e4ce6,0xaeaeb9d512f273b27c,0x919233769caa7deb9f,0x44a520398095234478]) (by decide+kernel)
def stopd9_7:=stops 40 [0x1e17e13240bf1040bf,0x817e38817eb0817e4,0x817ea8817f60817e6,0x8817e41717ed8817ea,0x2fd0f6017e00815e8,0x23f8fe8fe3863f8e1c,0xc7f47b1fd1ee017e8f,0x17e75e3f9d7c02ff2e,0xfc20e017f00d17f2a0,0xbe0122fd3402fe01e2,0x84cc02fc4402fc6402,0x8e805fc0585fc0785f,0xb6805fc0545fd8805f,0x8057c0445f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_7:stopL9 stopd9_7:=stopg9 (stoph 637 1482 [0xa079c0e8f360205084,0x3f474303cf81e780f3,0xa006101adc4f21d343,0x3d00463b2870eb200a,0x8cd693ab4f0d0f422c,0xd0e71dd80ee206b701,0x4b01e8c0f44077f03b,0x4e07a603d28947a400,0xf5607aa03d481ea00f,0x8154007303d6002900,0x7a303d101eb40f2a29,0x7b103d801ebc0f5c0,0x1ed0231ecc5a1f0f64,0x81ed80f6a005403d68,0xc3b4f9e1f012c02039,0x7a303d10b069dde1ed,0x12c07b801fca281540,0xfa069844603981ee40,0xd3812c199e43a70676,0x79603bb80c5a4ead67,0x7ba03d181e88012c0,0x75308f7a2d1ef00f76,0xf7411815400730117,0xa952d805403a781ef8,0xf040f80007303df80b,0xa3a947c31176c3e101,0x7ae03cb81f10383ee7,0x3981f1800a807c50cc,0x3d150ea207c7128420,0xf9407c903e40662f,0x4e8f9607af03cc0015,0x3e600fdcac72812f43,0x3e681eec0f6007990,0x1de023b601dac387ce,0xc0fa007cd03e780938,0x1e47d10391875d01c,0x47875601fe8289c073,0x7d20cc7b103cd01e2,0x8ec01d4ec06e008fa6,0x3e907423ea01db40b,0x8e7e3a0a01d42047d5,0x80e920be3a401d0007,0x72035c01ad44f21d4,0xecc1c3ad81d5c00e60,0x469e0a856aeba1db80,0x76f035c01ad4062d27,0x78003be01de00ee40,0x78c03c301e140f08,0x6c07b203eb01e4c0f2,0xf8607c203df01ef00f,0xfa007ce03e581f180,0x1f5c02522c3ea81f4c,0xf6473f0fb022043067,0xb047db03ed0f33dad1,0x4a446ded1f740fb815,0xf081f80387df03ef00,0x1f8c025207e21156c3,0xba2d1dd0587e503f20,0x1e228fce398fcc098f,0xa16d87e904e28fd01c,0x3f60c63f5804cc447e,0xed01b010c0d882662c,0x93dad1fb803381c4c7,0x5b6067007dfc7ef0e8,0xa36759c1c08b111fc0,0xfe43c3f88b47de160f,0x78ec0998dfdd11fa00,0x1af40fe8013303f982,0xb6340860ec51af01b6,0x28fec39810c351fd45,0x802ea3ee8976d87f70,0x8c7ed1ab2756facc7f,0x223fd86628ff407f91,0xce3fe097601640d02,0xcf807fe1e1ff444086,0x7be23ff8f3380b6258,0x3901ae4100019f53,0x3f3088fc42d9228086,0x387eb003a818ac1db4,0x770035c818ac731fcc,0x7f90400802180eea0,0x6101ae82366269004,0x40282010100611dbc,0x316035687e71ef47de,0x18b02370b815c00a10,0x12ccc8eec0771035d0,0x2b8010c080708c806,0x852020100407fa02a3,0x1a405889014080916d,0x40ae0e20305bd10218,0xdb408600ba0015c231,0x5817404c7770681a63,0x10c224e5901c2d2034,0x3c0ae17306ad02b80,0x2052040010c25aff12,0x348120ef6a3f18b102,0xa0976e60430464098,0x2b3a8fc82d147e804,0x6658d5c220430346b0,0x8f403901aec7881511,0x61c7e503ed80f1f644,0x7503168892743f48e,0x8d0fe81de1fb0010c0,0xb781aec0c5a39cdf5a,0xf607f70c8ef0077203,0x2c0086040001ff80f,0x102a08110407820201]) (by decide+kernel)
def stopd9_8:=stops 40 [0x3597f97b28bf9468be,0x8fe30328bf26b1fe51,0x2fc7447f1d1945f8c0,0x3f29c17e4c23fca261,0x7c82513e82517f29c1,0xe51e2fc20e517e8251,0xe5122fd34a2fe24a2f,0xc44a2fc64a2be56a2f,0xa585fca785f84cca2f,0x8945fca305f8e945fc,0x6945fa8945fca545fd,0x9457ca445fca5c5fb,0x1065fa0705f20344f8,0x4110bf4078bf40]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_8:stopL9 stopd9_8:=stopg9 (stoph 444 2071 [0xfe0125014278d1d6e1,0x5b604942629b043680,0x234824a11514209207,0x82101fc13d8359e4f2,0xd0265d65a901545e25,0x74374c5005508104,0x88454c7ed6c02a804d,0x25010d2256a33b045,0xc07a804a02242ca362,0x86d108a094004a0259,0x94696432a304cc3936,0xa13080aa2c81b791c,0xc1080fe1da5d4bac9e,0xed044b92deafe91126,0xcc4ad08407f0968520,0x721fe096cd4957e8d2,0xb9659f1d276cb140a,0x101fc200aa12d0a5bf,0x80798b581791c12052,0x400fe1c03f840a5a9b,0x389ead2a644ecad08f,0x381100d921240e9512,0x78d007f01364e284cf,0x34444ac9e15adc2e44,0x7f0802a8480fe10e11,0x20920b407f01f2040,0xaa1d147c22b407f18d,0x80154192b33a382080,0x53de285d4f905c203f,0x32946689db07de4f17,0x15a11f0afe8163046c,0xf102363de4ee80aa24,0x1b1d98cd900aa2d408,0x4b00aa0203f84b7901,0x80f5017200aa219321,0x841509dcad22e89d95,0x801fc0340054f8203f,0x68013651ba743e11f,0xa28058d2c09980a142,0xb2a3907a441e120073,0x1fc3924729f97a41ab,0x31201fc0a102203720,0xb2f3f10e924237b727,0xeb3ac04d8084b1b232,0xbb94fdb9bb7253bb6e,0x8b53afcd91b7c3a279,0x5afdff0e9b7d4c6200,0x44fa5a29ee40bd0d8a,0x471021025ba7a6]) (by decide+kernel)
def stopd9_9:=stops 40 [0x41a8bf4048bf4098bf,0x40b0bf4020bf4030af,0x7065f85c8fe802e4bf,0xa8bf4060bf4038bf40,0x222fd0282fc3747f40,0xc97e1b63fa00db2fd0,0x4af4000af1991fd00c,0xb29a2fceacd17e8068,0xe31fc38cd17e2ca3f8,0x345f8488fe12268bf0,0x5f8969a2bc4dc7f137,0x5fb8345f38344fb834,0xf8868bf3c68bf08334,0xd468bf2468bf4c68b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_9:stopL9 stopd9_9:=stopg9 (stoph 792 1026 [0xf3d888309f08b4011d,0xb7534442822104aed3,0xd168887025a0c64430,0x88179d393ece4f132b,0x88c044582228111208,0xd27e5016c3a127d2a8,0x11e088e06cfc88d1a2,0x24c11242c448822401,0x504240168423a44a02,0x9f9405b043a8c42887,0x280b63d368d444a826,0x67e4f15644b013245b,0xfbbc951130346a225c,0x44d8226811321cef94,0xc8e39a5113a089c14e,0x66b02d104e69f61a9,0xec113c37ca21100ef2,0x280113e08950440021,0xa40451822885a45082,0xf405a302a30d46f048,0xa50eeb353b883f068e,0x8229827eaea7111a08,0xa818fd4fd5d46c6453,0x5808ab0455022a4188,0xa2dac3e4fd5d5cf511,0x4813c8c8ae0e76e915,0x4116008af0e327f18b,0x459033aeb37ee3a22c,0xa7ddb8ced93eec88f0,0xed7445a822d0116639,0xec77b033604fd83e,0x5b8890f408b60ab884,0x45d022e4112008b804,0x80881164fbadf6ba0e,0xe022ec3b6ba227c113,0x60022fc117c08bd045,0x6dae9cedd230427ec4,0x2cdf230c07e461075d,0x34f918825221010921,0xee48bb1ae454022807,0xe4640231c118c08c50,0xd7e48c909f749dff0,0x88504250232c5a2465,0x119803da45e0311420,0xff5d858502d7f12334,0x7a167fc3e322f43b9a,0xc87c0e0fcc8c711b48,0x45482288112c088712,0xa46782338119808af0,0x1a208be0adc46804fc,0x34827c88d0e863c8d1,0x11a808d30eb95e5d72,0x115426cac62d281024,0x46a8278919c3922fc,0xc8d609f95d69b28074,0x48d7195d118408b30e,0xc42080c652a6acc454,0x388ab0451823605b2d,0x23686ff2ec46c822c0,0x7e45a08bb94f911e1d,0x5a4480b072ba236c0,0xe5756231c11ba1d237,0xd85a60205047175dbf,0xe1cb88ac195d114829,0xc0816399515e61e88d,0xc42103477c03368169,0xc1104087d043c0dfe9,0xc411be089d044b8222,0x3919a08c801e460022,0x88de046d02354119e0,0xec8980446075d6c8e,0x9446d8235c118608b5,0x8e1016f91c034ca0ef,0x7180da4710d7104c38,0xd71050388e41a652a4,0x239839510305824728,0x23a423891d008e716,0x2375be9941c8eb0475,0x477023b43b4ca23b0,0x88e304700091e008ef,0xbf148f218454b23c45,0x8247a0711ca1191e62,0x16c791ec35c8f515fd,0x7c8711f008f712c8e8,0xc8fc047d823e861144,0xfed84511fc08fd11af,0x848f10480023fc3b5a,0x902020b07120232aa8,0xa8020b81034120635c,0xc09050cc9040eb045,0xaa242011d42d241c12,0xfa2c48582428121232,0x21c090e04868243011,0x59654b955121e37f89,0x8dc20c074910110e55,0x5941b465244411e82c,0x8a824501226091216e,0xdd965122e091608dc4,0x11c808e10124606ff2,0x6994488024040723c8,0x891a048c847ae20c87,0xedd24100a473020f87,0xa1c12470123611eff4,0xe08431608491e0e923,0xc12420846049007123,0x82490049230491010a,0x280493824984654492,0xb076f9324a45a1afc9,0xfa495824a805d8ebf,0xa323a011ca35da4960,0x7699cb5f91ea08f31e,0xd125c092d160e48c8c,0xe08c93018f5c92f18e,0xc768931020d0afc40,0x9a80926835c9330499,0xde0e89920a278a9624,0x26c092d162490083e1,0x91ee09371c9a78af1,0x8027f4fae76f92702d,0xfec49d0478c9390110,0x24f405d8c93c049d8a,0x475025000493f049f0,0x699c91304830b48f80,0x7f6250423d2ab96ad4,0x8c9a89250210825086,0x939424a28b494404a1,0x4a38706c4a307738a8,0x1292094818c4220]) (by decide+kernel)
def stopd9_10:=stops 40 [0x5868bf1068bf1868af,0x5468bf3068bf1c68bf,0x68af4468bf5068bf,0xb1fc4edc17e88ee0bf,0xe3f89fb82fcaac7f13,0xbf0af1fc2bdc17e27,0x7f11c17ee0f17e106e,0x5ee3517ee0917e99c1,0xc265c17e21c17e31c1,0xc7382fdc2c2fdc3c2f,0xdc2a2fec382fdc182f,0xdc2e2fdb382fd4382f,0xf30f1fc0382bdc222f,0x6811fc69c7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_10:stopL9 stopd9_10:=stopg9 (stoph 617 2378 [0xc508a895e2b5007f0e,0x24ae1565d0d08460d6,0x1b9432a45e93d48e43,0x4542120f23019c02aa,0x1919723c49ae989797,0xfd522a6926460aa872,0xa51e21280d91c09186,0xff674a8417451cabfa,0x217235642130afec1d,0xfe89e38c829ef43451,0x3b5fea2b4255002a84,0xe901fc2318a617bea9,0x1fc15d11aa2b13ba1d,0xabf645650a99ebf48,0x5b201fc3f09922404a,0x15808706304b9c5b48,0x60a9e5504c96235842,0x889a497693933018c0,0x216075180ec019213c,0xbf60324113963f7654,0x447d233b81051cb626,0xb42ba3807400490c2,0x9107c25c483c07f0e1,0x76b42170f040fc124a,0x749112a25a4d8b5e19,0x410b162c6c7cdc4304,0x3ea3a9b5aec08808ea,0x3343ad082161314d8,0xb09449dbdf57ed5bd,0x38e5d65b4cac894a41,0xd26564c62ea17453cd,0x53c844a9e5ae48ddc5,0x40ef08ef2456a24369,0x2e04c426d2a4e599a,0x763c48880ef0ea01de,0x8a3b497197929d4aa7,0x160a0802381c9b436,0x6d9294a65ee253e836,0xf872a4adb730220729,0xe03cc702e7d8a59d10,0x24e96daf226893e9c7,0x12536022001e612cac,0xf900f316e57428c09a,0x495a8fd02f42534e93,0x494d01e61d27889981,0x20440768eda964e3f2,0xb95a1d2802203a29c9,0x69292a26e684e10b89,0x83003f859e8c11d2ab,0x85a72cf51356695cc2,0x727241b7b392d84090,0x5445d4535ecde90d12,0x95470bc8ec0880ea10,0xefca7d3b022025d4b2,0x6819a2ce3c4b080880,0x91c02b5c044076ea43,0x9155cd1c14b00ac87c,0x291476c82811033131,0x98ec46d00aa2215a2f,0x1edcc088002a8e6c9d,0x9d082622cec02e502,0xe148a3622c62f25a2d,0x5c011011d671a76032,0xff80880ef9452e9d06,0x8227720411c1674820,0xe4907874c1c8eab28b,0x4e0a113a342a788841,0xf860680880ac9a9505,0x351ed6975cc284003,0xe7611243a49c89fa73,0x7474502dfdb8e26465,0xd1cee296b7427e5bfb,0x2ddd461b465447e76d,0x9700ac]) (by decide+kernel)
def stopd9_11:=stops 40 [0xfcdec7f11f1fcf4c7f,0x6b8bf6c1065fa80832,0xf800832bc20d117e10,0xe2932fda0c7f3c28e5,0xa91fcf15497e7c63f9,0xa23f9e0d12fca547f2,0xdc7f3c16e5f9388fe1,0x48fe79aa4bf37d1fc2,0x8917f10f17e33a3fb5,0x9e17e20f17e30f15e7,0xf17ea8f17660f1767,0x9117e79717ed8f17ea,0x31fc48e217e00f15e7,0xa98ff1054cbf12]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_11:stopL9 stopd9_11:=stopg9 (stoph 551 2503 [0xf28e9680c109fedec1,0x408ff6e0c104173fdb,0x80ead49358656af496,0xb1311fedca1a55680d,0x16e1b3913681b003a5,0xbd42db87022c450053,0x1d825b19405312856,0xb6f874a7b51300940e,0xa425461dbfaa383f2c,0x25a44929db22e0f80,0xe8a91820e1e049001d,0xea5869e2a956b18ad8,0x9be5898e8c42044c8a,0xf5b75db8d3507d047d,0x3ea63f2b723b48db60,0x6c681dffd4379166fc,0xf427e51d14b7b421db,0xac27f0da21da9ae7,0xf16a4b7a662b9b7d47,0xb3fdba5b8e567b0442,0x63824bbad4063813e,0xad31a43bfe802b0d71,0xb67f48f015825821db,0x808f44a5c890e805a8,0xf816a13db75b3cfe21,0x9b4ee3886d6a13ea93,0xb586dd500531adc971,0x3040925c47f4014c25,0xd482a610d2ae7db415,0xe914b775826b3e36a,0xd9d6877fd358fe0458,0x7d0e0ad08a00a607f0,0x90a0dad014c02b439b,0x6298fa1705984214cf,0x544b34171fc1661143,0xfe1b3f5515b3f80ac2,0xa21a0b7dc68909258c,0x9070e0004022d0d11c,0xa67cbd086a1dd85c95,0xffea526fd32b58e17,0x4374cf9ba10d825ad7,0x7a3f80a611ff0f2cb9,0x1b2cfd886e2d0efffe,0x89895a1f59e2b74b53,0xe857214284a4439087,0xd2d46c7c06985e1d74,0xdb1221f0475a1f5bad,0x44c8f0aa7e4286092,0x87090925b19520d402,0x2659043f0eb51190b5,0xf654b5d2e5bfe1d31a,0x1212700a41987d5ff4,0x3d34ca96bc24c66090,0x52208080622000e041,0x528e52883c3ce20e08,0xed6844108c9cb09993,0xcfca6cea35aaaeb6ba,0x8658bfe98f9984c903,0x694ed039846c143844,0xc81ff9d723b0c6de47,0x8e8a024c2c148bb4e,0x92a269894e03b8]) (by decide+kernel)
def stopd9_12:=stops 40 [0x8f10bf8848bd8848bf,0xc6217e38a3f8638fe1,0x1bd2ff2fc7f3b11fce,0x2215e9a217a37a3fc4,0xa217f11e17e22217e3,0xa217f11517f62217e3,0x858fe02215f11117ed,0x39316e39317e25e3f8,0xef10fe98c16e98c17e,0x5fa6545fd84c5fe21,0x45fa65c5fb64c5fa65,0x262bc8947fe43fa64,0xc7f0f3245f921952fc,60]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_12:stopL9 stopd9_12:=stopg9 (stoph 580 2624 [0x94fbefb70e296fea6d,0x23c5aa0420b628ac7,0x402b0d64ec10158095,0x2b08aa0b184b67fc4,0xda2914707e80b180e8,0x78b201ca114ae69fd0,0x420404bc4531a2a09,0x681381019e14ece08a,0x40367033c03eff14a7,0x234dd1e43fe878a016,0x5623304c85a0588b05,0xd3312a82304bc477f7,0x304a696f19529c6ea,0x16e14400e101d24841,0xe404203129d9ab44ab,0x10822b8edce85e9322,0x9f24c5ec52ccc15ba0,0x8162009c11a732b6ee,0x6e04208a07ef9b8eaf,0x207eac41320ef5d0cd,0x6f18ea7313405e0210,0x6b3fca89021046d0cd,0xac2dc3f4f5f11d1f,0x3feaa9c248cb102102,0x804204c527005618dd,0x64c4991362081c4522,0x6b4095c0587861c285,0x4543740420b92ba1a1,0x20e03884a46a52674f,0xe38474808401e42520,0x235889488907932304,0xc09e8b206dc70f171f,0xa52927b5eaae8eadd1,0xbb6add1cec209c0b5b,0x8e9a074da84fe753ba,0x181701208389fed0e9,0xc2077c47e684af16a7,0x584eac994ff14e3041,0xe27fdcb7df144e920f,0x60da81d4aa7feb1834,0x6b809601c805f89fe3,0x4817e3717629758f91,0x74817e139925a997ef,0xed5255835785433e8b,0x14a8949ed4a9541151,0xfdd1279ff303896812,0x2a5bf9146f81702d47,0xad3123ff3ff6074c5,0x7bed401d82463004f,0xda1204a0753d39c016,0xa43e918b7c0b809680,0xfad2c5aa54605c06f,0x97471f64b01486ba62,0x40b7fc606d002c425a,0xf025b8b74812400740,0x353d6355eb50cfc05a,0x69a87aa54a03b82590,0x1228491212c2b75a29,0xb9d8077002c44600da,0xa096e1b392d0e8b919,0x5641433f816dc3c40d,0x8012e007be2826052c,0x2ab6b1faf72868002d,0x912d9510501701b138,0x24641d39282564bc92,0x3c4bc20405c001c419,0x13e842a3dfb3d59bee,0x2e42799e50d8b03485,0xe4caa2d51155a25e01,0x70da0948c9e8289164,0x11dbbe493723bb]) (by decide+kernel)
def stopd9_13:=stops 40 [0x51fc254917e48a8cbf,0x25f8aa8fe2aa48bf09,0xf87f8fe483fcbf241a,0xfe48eccbfdc3fee245,0x48bd683fb4245f9d98,0xf0bf1048bf1848afd4,0x48bf3048bf1c48bf24,0x48bf5048bf5448bfb0,0x48af4448bf24b8bf6c,0x96c7f26f1fcc5c7f00,0xc76a2fc33c7f3071fc,0xec6a2ff5182dc76a2d,0xf5222fdb6a2ff52a2f,0x6a2b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_13:stopL9 stopd9_13:=stopg9 (stoph 816 1746 [0x2ae815723dd2abde81,0x5d80d832af078abb16,0xf82af83380c80abd05,0xac213f95820ac0055,0x12b1415880d0c51586,0xb70e56382b18024e2c,0xc80b217ac668ac80e,0xcb056502b24141c118,0xacf056702b3415980a,0x13f957a252b4415a00,0x785a8ad305690b49ef,0xbb551656a82b504a62,0xa84fe4a0821547360e,0xfc15c056b056d67127,0x874795b00ad704f789,0xf2b6c5a56d0f7ea56c,0xba0adc0038802d87be,0x4f788f4656f82b7815,0x70657082b807b6cfe,0xc800851e95c63de571,0x7160865730172b9415,0x413e20ae80a82640ae,0x15cc05c0b1003682ba,0xc64468675611a0214,0x15d80aeb14c0b10575,0x290014860abe1e2ac4,0x603e57002b482a0480,0x2bb419c57282b90014,0x8199d58428aed00428,0xc15de0aee04488267,0x3028c15e20af001f29,0xbd015e60ad40579035,0xe00a3057b02bd40712,0x502143e145001c415e,0x141e03faf6704d1e38,0x2c815f01c05182900,0xbec01200afa057c8d7,0x1460395fa2de257e02,0x1e95fe3de57f002c40,0x3a9a3028c00e200b6,0x8013803670658082c0,0xa50a62a30e06d02c0,0x55f82af015660ab20,0xc57082b4c14820a44,0xae602e04282bb40146,0xf48cb01058002bb418,0x8d9c99d058202c0c41,0x82c1807fe960a0a441,0x28344ad50583866042,0x18a0a2c16120b08004,0xe078f0393c921a83ab,0x21416162c585008ff,0xca2d89482094204470,0x61c0b0d004282c3001,0x15b20b11058802c3c1,0x1416262dcb12110228,0xc5816260b15058a002,0x2c60162e00b1057302,0x15e02df794b02258c8,0xb0089c163409f92c14,0xa42003882b2467b455,0x575027e415ac15b6dc,0xda2658602c1838af10,0x71005b0267c112a20,0x82c7033b7290816360,0xab71e963e0b1e058e,0xbeac5c059002c41594,0xc8cb20058682be03a,0x816c007105908895c6,0xb10072877a19add9,0x2c8c44aff0a939644,0x57cacb1e0fc07100b9,0x19817216e62658707,0xd82c3c15f22d9fcad7,0x82c90016c007116e56,0x13f95981db4b260592,0x74c4f12c4015f409fa,0x9fcacd069422805938,0xe2b50165033f04285b,0x9a27372a96540b290,0xa76fa08502c7016562,0x165a2262cb0165827f,0xc13e20071059700428,0x99054b311ae59802cb,0x882508a415b20ad505,0x1293b8af215f2b3815,0x8cfe5960b5581a8b33,0xe4a18a7e6d541161ef,0x6580116058e828404f,0x500458166829fdf3f9,0x9f059a88cb2b3c3a11,0x1e1ea44b3612a3718a,0x38b39059c0f7966e0b,0xe08edc0b1058a82c50,0xb6003882ce816700af,0xe96780a98059d88c40,0x609c071005b0b4b3d1,0x887fdf2f5cad00e845,0xecf9465898367e5758,0xb3f059f0a662c7c443,0xb0172bf05375b81620,0x5a002cf844ae216e58,0xcf68ab8055a008b006,0x70210148a0ad105628,0x3880f27ec15b4058,0xafd0e2bd815ea0aec,0x3cb18058b82c241610,0xf2006d613c921a81a8,0x12880897042b020000,0x816820b1a052282680,0xd0165a0b27059302d0,0xd00167e0b3a059c82c,0x8761216046d6e05b02,0x36e5a2047e76ddc5a1,0x2d5b968c1d1b168a0,0x2ad2d1c049ede49a21,0xcb4811251863e43681,0x2fe0b4a18d996921c1,0x93461c68f22222db8,0x3416981d12d2c5b6f6,0x2d3806dc08b01f7f2d,0x1b604520a80a8b4f16,0x82268113200f103c90,0x4905a80b6dc9a404a3,0x4072d486fee2d4444b,0x4416aa0b5405a9803c,0x60382b0005605ab02d,0x31819e236a32d4c169,0x700d00ac2d2d6016ae,0xb43182b00b5911b652,0x25203b8ed0f12d6c16,0x5d1696a81cffca5ae0,0xb5f16c40cf05af094b,0xd303fe1cb481296920,0x3482d443809405aa82,0x9205338033c16c0225,0xa05a382d100780e800,0xe2d84019e008401cb4,0xb68451fa7fea5cb560,0x4822745bc0cf03c981,0x2d6c16b00b1a01e4a,0x2d80019e0de5ae]) (by decide+kernel)
def stopd9_14:=stops 40 [0xc63c2bc40c2bc2946f,0xec0c2bc6182bc70c2b,0xdb0c2bd40c2bc62a2b,0x81d32fc6222bc62e2b,0x7e2fc30c7f0c3105f8,0xf0bf1033e5ffe1fc4,0xe8fe27a20bf10f0bd1,0x7e20714bf1016e5f89,0x5f880ff2fd90fec841,0x20bd1108af8c3f888c,0x17e20c17e38417e132,0x17ea0417e21517f604,0x15e21117e21717ed84,0x14f8fe004]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_14:stopL9 stopd9_14:=stopg9 (stoph 1017 652 [0x3bb081e00a68a9cdf,0x806f20342816d409ae,0x2209a5042c820040f2,0x6c60b62058d8296814,0x16ce0b6605b282d901,0x6d427944b45b482da0,0x874a0b6d05b602dac1,0xde6068602db013605b,0x5b107ee9c40101e540,0x4980a0205b70b4b630,0x16e20aea05b802dbc1,0xd438b7405b98b72dc8,0x16ee2dc3be545bb02d,0x3cb01a1c325bc82de0,0x364072dec16f40b640,0x2df40af404dc05be01,0x7f05bf07fc9a604500,0xcc13f20b801696ca0b,0xe0817020b8105bd02d,0xc307170a0b8405c182,0x82e203315bc44b8705,0xc50b49e501cb89026f,0xc085c60717160b8105,0xa704a58228410b403b,0xec16e82d284816cc09,0x79703440651c5c082d,0xb8f01dff2e38171a0,0x2e4417200b1c1694b6,0x384172615c58605c90,0xe2e545a50100e5ca01,0xcb82e1c172c15cb8b0,0xe03bfe3cc01a243285,0xd38b1d052e0284c16c,0x8816dc09c403bd090c,0xcd82e6817320b98031,0x1c3cc81bd4447eb05,0x58f0897382d293016d,0xb9e0e2e0817160b9d0,0xe80325cf02e7c00e80,0x332e88077f28ba10e2,0x3a02e7c17482d2e8c,0x1f0e5d382e98174a1c,0xd08b290d517520ba80,0xd502e0c163e0a1403c,0x5d601bdc1756075505,0x75c0bad1695d400740,0x271886e8b9e0e2e1c1,0x5cf0665b4801d03ff4,0x175e081e1684e8baa0,0x6025d902ec42b22ec0,0x418bb205d882ed0176,0x616e80a2720f6de2ed,0x62976a213a17347a00,0x797703d2edc176c1dd,0x2be2da827e0ea2ee42,0xfd05dd8317740513a0,0x55177a032014177806,0x10752a5df070bc1d51,0x7ddb5f7a216c258bbf,0x1b7a0fa2dac3b2c802,0x3cef30dbc1f41cbc01,0xd83e8bb5062f081782,0x68d02dc82f1017863,0x1c42945e301e78178a,0xbc805da8093ba2ba2f,0x61189cc04e51e97920,0x46745e582f281898b7,0x179e0bce05e682f30,0xe902db017a2214a2f4,0x503af56097a60bca05,0xc077c2dec1e25ea82f,0x4142a11c6744d40139,0xeb82f581796214a2db,0x5ed82f6817b20bd805,0x17ba0bdc04b700c1f4,0x2f20583b005ef82f78,0x5f001e847868e05e48,0x5b15d3995ebb2f843a,0x60be203d1037a5e58f,0xd6ee65395b5cca717c,0x1e8c0d1e052f287add,0x5f30b77328be505f20,0x6e409d00bcc1acbe70,0xa0003f8f4806f8061,0xbea0e5d17d22597d0,0xd18f9b075ab15d17d6,0x745b7055c4ff01fc94,0x688f897d80a0003fb9,0x7f72e8397de0bee05f,0x60bf205f88965f80b4,0xb2fd817ea0bf41697e,0xf4a06f9034802f346,0x4b2fdc0fe50002018,0xc1d2fe817f213fa2fe,0xd878687a6037d03179,0xbfd05fe0295442b45f,0xb417c00bb6062ff844,0xbf417fe07a70348813,0x2f8817c80c0003cf01,0x7fa0bfc05fb82fa033,0x300442b460082ba41,0xd6712d1806006a0601,0xc0505f20301016de3,0x18100c60382fa8180c,0x349013b818121d15d,0xa09a90452867b047a8,0x8b700eb5f6a2b8c14b,0xb418160c0a05f10896,0xf0d181c0c0d060602f,0x60883040181e0ae90,0x875b95500398260c12,0x113058182a0c140608,0xd20bb7058688968c17,0x7868c1a060c8306015,0x402830701836068d06,0xf625a3004183c0c1d0,0x165f583080183e15a7,0xcc38c2f15d1842215a,0xde013bc2be979e1d2e,0x3d501ea40df6069302,0xc4745f182f940bc2b4,0x440c19060c03004465,0x42a1f8568c2310b518,0x98184a0be5061202dc,0x615a30a047cc270630,0xdc1ec614878283e1b4,0x53810b807ab1287d2d,0x7e16a2dc81642224a2,0x85625c49461502f8c0,0x82ee0176822ca30b01,0x3d2f8417a20bd005dc,0x80702034a016f409e0,0x7030b44054e201c0f5,0x17d20396c60b62061,0x6818060c0205ff02fe,0x2f0e543cc230611030,0x81a540a5e90f18600c,0x2ee9c61203010323d6,0xd018660c3206188b7,0xc35027881fec5df03,0x45402661b015ec09e8,0x280fe23f80a60be60,0x61503098184a0c0a06,0x5f682fa818700c370,0xc061d830e8187209f1,0x3d0ab374a83985e0c3,0x545b98b730fc187c0c,0x31000fe5f3030cc3a,0x61d16518840c410620,0xc450cc570063110188,0x38671f53f311809ee0,0x2d312417d60c48062,0xb55233b1bb943f988,0xce31bb94ccc3faa5eb,0x83018334fc7f014c17,0xee50730c044c270605,0x7728b740cca1603fda,0xa7e3f98800be7061a0,0x1e317ae2cee5189405,0x1655affcb3034387ae,0x6f68fe6260312c4055,0xbd8163138189a0bf41,0xfb0129e07af028d2c0,0x313c3fe1e5981c07f2,0x80c6288314017b21d,0x878aade24a801ec00e,0x41c5fd88768c100607,0x315018a609aa0ef18a,0xd38c1fc4a0305f80d7,0x4f1fa62b0315407e9f,0xea2ca314818ae0c4f1,0xd8316818b20c580e4f,0x5428b292fa31707a62,0x1741a3d88150bda06f,0x8538aeb060881796e2,0x18c4101f4c28d8c3e9,0xb778e8c5f062f03174,0x22a8232f0438c1711,0xa202a01d0185622609,0x5e982f08177e2a118b,0xb7c04f901874c0bdb0,0x101007b2038481a5c0,0x93414080bf101dd16d,0x30a015d80c14060482,0xb8185a0587bd746160,0x36f01d18940c440e30,0xc285bba26308b18c00,0x8c80c630c98c409ed1,1]) (by decide+kernel)
def stopd9_15:=stops 40 [0x9305f84c8e2fce047f,0xa3d85e8fe132a8bf09,0xf84ca22fc265417e17,0xf09900578ab8fe8ee3,0xf1785f9338fe4cef0b,0x5a3f956bc2fc7c47f1,0xf0bf1bf1fc6fde17e5,0xbd14d78578fb8fe3ee,0xbf30f0bf1cf0bf58f0,0xaf44f0bf50f0bf54f0,0xc7f0b51fc9347f00f0,0x2c2fd1fc7f0931fc7b,0x2a2fec2c2fd6182fc7,0x1b2c2fd42c2fd6]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_15:stopL9 stopd9_15:=stopg9 (stoph 604 3173 [0xf31ed05b85cee296b7,0x534edf720766488fce,0x5ab12d88a02987fc3a,0xd00a605014c4521dc1,0x83646c1b5ff0e99727,0x5e45bf027d070702f,0xd4e3d651a7017c0f27,0x1a645bba56a02f8226,0xa217c101407b503858,0xb8b004f0e952f226ca,0x3a05cdfd2203b044,0xdd7231c3006d194092,0xdf6f60a6ff2dd6a46d,0x8e2b8edfc18805493,0xd399c80b03868b44fd,0xe0c4045c204ea76f69,0xad3a71a3db01a680a1,0xc0e408911520f34470,0x1d85c04d00c2c5c8cf,0xa46d042c38295164f9,0xb2790fa58aa9dd705d,0xbf0e8a4125160f902e,0x6b854a2544f189fc03,0x298e6c115515013b1,0xe04ec2294ada3fd094,0x14c5a09d84c7c40530,0x288d00da117253bb50,0x3235195399ec114003,0x1b4118a701622d04c8,0x440da0e46cb27bd318,0x792206d0701b4137f7,0x5386d19429603dc032,0x7251da5ce80e516e37,0x1fb006704c8c13937f,0x1a740b6ff409609958,0x4addc9543c09a03dc8,0x6f4ad923dd01a780ba,0xc8b9984f15405303f9,0xa8c3b601aa124889d,0x27a5457c0802981404,0xc3100530b85dd01aa1,0x7be2a81aa135f1b935,0xfcbea385609542b172,0x22cc997bc057002981,0x331457106b43d601b2,0xd7c606c8014c265aaa,0xd5b47d00a619666155,0xa6270bfa540d9095,0xfb805302da86015c26,0xc9e01d845593850ef,0x80740049072f270f76,0xd900ce0f92427389a7,0x2dbc303b41022a41c,0x5cd70f02680f78069f,0x3b4890c206a116b72c,0x640dba23f3b6e10490,0x4407014105b819a229,0x1b0a0a2d4a524f6dff,0x7f702f62289d8ab1f2,0x115a19ec11420233d4,0x817c0894a472d6f845,0x5e40162071c04286b2,0xeb52df90da20be040,0xe1dff4ccb532edc12f,0x82edf048c282b5118f,0x345670b8a162296a5c,0xf22b2c66463fc43942,0x399987f73ff2c811a2,0x36a341fc3dadf048c2,0x20ffcb2641cc11d215,0x8810a2d3a4ea32cc6a,0x8e4b51a00ec091132,0x6f82463b138094]) (by decide+kernel)
def stopd9_16:=stops 40 [0xb0af5888bf58b8bf,0xf1c5f86a8fe38354bf,0xfc707797e38404bf16,0x717f807f1d80bf0ef1,0x1c3265f8e0d12fc994,0x6c38bf1ca0bf1c60bb,0x835caf1c88bf1cb8bf,0x178e2ff40fe3b417e3,0x811fc704097e45e3f9,0x1c578908fe38484bf0,0x82fc5b47f16d305f80,0xfca74c17e2e23f8b89,0xf8fa8fe19a3f866982,0x46d1fcea47f3a9305]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_16:stopL9 stopd9_16:=stopg9 (stoph 753 3158 [0x230df334c19a4103ee,0x265e8d7966590f07c1,0x4bc5a66a0753151ba,0x20cbe02f4ccd500588,0x5580fc603a00248198,0x8197e03996e0cb306,0xa1a25c0670064033,0x3c0f7c071203518170,0x3ea6ae969c2e091820,0x9920cc70e335802460,0x2460cce0015833281,0xf8a2623dbe66a03344,0xc0099ae050e1ad9ecb,0x5a1336c19b40cd9066,0xcdd0eb2fe05003370,0x39328421236a898e26,0x19c00cdf16335c19bc,0x21ccce106e02a01c50,0x419c80ce30ff8714ce,0xfb0e9e0ce706730339,0x75009399d20ce801df,0x677033b419d80ceb06,0xbc726750143c06360e,0x42db19e20533c07333,0x44c7bf06798704399e,0xb033d03b77c809d9b3,0x5193c0f9013a03da02,0x833d81929a28cf50ec,0xc133e819f20cf8067b,0xc510002b00d8805302,0xec5b3fcd1552572544,0x19f81c78bd02740733,0xe835a97ba782ad0158,0x7b0015819880c17a04,0x3a0cff0199fc0cfd06,0xde7f77aad33d401,0xd020ff8734045b6f9a,0x5a8b57fa34101a060,0x4201a0e0d06068280e,0x68509728d091345233,0xac2d34341a180d0b0,0x45a8cd0f068700eff8,0x6888b6df3440172342,0x83bf4e8789a260d120,0x3288162356a5ca33d,0x25345c1a2c0d15068a,0x7014844d4a33f41a30,0x1a341d8c076068c82,0x25038d19068d8016,0xff0e68f0dfcd1d068e,0x61dff8809e0d1f12c5,0x5234e83e67f0776a54,0x691034843b534806b9,0xe80d2008e2edfcd230,0x1a4a1c692017024800,0x1066c00e28b88f3498,0xb4ebd6b33bc19d60ce,0xa140d00067b8349c1f,0x4068a0328c14234401,0x2a0694834a03ff2cd1,0x51811e696034ac38d,0x6760338819b235809e,0x2c19f00d2d07c8cf00,0x68a8345400e00d2a34,0x6978c6029034b81b96,0x1a540d2906e03800e,0xd320697036698834c,0x8004f01e080a641a66,0x481003e001c5c0d4,0x35f9d00e00d351634d,0xf12654fbd605581d72,0x662831a01a3469b0b4,0xd1d068e071a42004f0,0x9900e69b834901a420,0x60d3a069c834e06fe6,0x98834c002fa1dbf9a3,0x707901483fe1cd3b06,0xf69a7a0d3c00be8a76,0x6beb05f407dfc05816,0x580a40d3f069f03278,0xa000234009e0d2e06e,0x4cda002901464230e6,0x20cf907e53ad467681,0x83429de688834301a0,0xc0d1600290d7264046,0xb81b023438d2b1a9a2,0x3671a860d4206a0834,0x702344405206a20b4,0xc103528143631e0a68,0x34ed53ed40290fca87,0x3494198c008d07fd26,0x3013c077fc05806918,0x820d3202e071834b02,0x5b32d5826a2835081a,0x35206fe6a388f3518,0x6405c39a9200e3002c,0x1c60cfac7ca3013c1a,0x6c80301014d835280,0x718035301468070f08,0xcde066d820440f840,0x2057d0677014a819ce,0xb01ae3abf1a33d019e,0xa4c29d5a7669f5aa8e,0xa080cff067d03ee8fe,0x52c1a2425ba3434079,0xe0cc70652031ac1223,0x440d1e068d0345c1a2,0xa660d4d06a6034981a,0x5141a861c69d834e01,0x7094d13018bfe6a503,0x4d5111b1aa00d4f06a,0x675538f69c6a90761b,0x36354c3b74d131e224,0x805406aa8b426aa076,0x4c08119b54e26ab075,0x6ac00a784ff1355c19,0x35645b1f5078f291f2,0xc1ab82d6c4d5b06ad0,0x45b2e54fee9befa0a7,0x26af88c7746af0357,0xb300a807a6b08b1ac0,0xd5c6d7dd40a108cfe1,0xc6b10dc05085b50d5f,0x4206655b135901ac61,0x882840d6501c67ff41,0x508dfc04f06b30b436,0xc7540278c77ed734e1,0x6b40177f89ace0cba8,0x26c450a884439ad22c,0x1605a6b50066853b38,0x58b4367033403eff10,0xa8c07022c4405206b,0x88bc86ce1d]) (by decide+kernel)
def stopd9_17:=stops 40 [0x6305f8c38fe30e60bf,0x6125f80305798445fb,0xe3fd82af2fcc247fb0,0x4bf0bb1fec05d97e55,0x7f61417f61517760b8,0xf2a11fec15097f6111,0xd800579858ff60c2cb,0x517ea8a94bfb02be57,0x7ea88d4bf0e51fc395,0xa82dcbf2311fc8c551,0x45faa6a12fd1f5517e,0xfaa1f52fc52c7f14b5,0xa1212fc60c7f183545,0x2a2fc5047f141545fa,0x1b2a2fd4]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_17:stopL9 stopd9_17:=stopg9 (stoph 502 3436 [0x7f0f10054810da59d1,0x3280b82863df14b207,0xb59a4d5a956fe4ad02,0x30edfe9c1430f25534,0x801d2364dfe22a4414,0x889290ae4229147405,0x1e68b8fa3c48485390,0x231d99d978839022c4,0x3c501b400c0c054a13,0x8cd043481f0c0e360,0x5e1578d6af5dfd12b6,0x67d211496524335275,0x8428eb7870f2f915b4,0x8deca26eb450055096,0xb8a6db7347079b053d,0x93cedefa94ab1ba173,0xd2ed021c23b90aa025,0xa01548f52c81021c25,0xf8a071f035401fc36,0x3a65ea4c5c0438204c,0x515564b5eda3f810e0,0xe131be0fee021c3f1,0xe42aa03fb9ff969f01,0xc15ee42ab01f5d6df4,0x440761bfcb780e9074,0x92003a0477202784f,0xc368ca15608a3b7f94,0x51dbf809e1ffa4b5d8,0xe96cd5560824211d19,0x201a77f3196090876f,0x55a012108edff18242,0x3886a068f8c06a9028,0x61974933d6614588d1,0x215707fc7131f0387e,0xac284933d1a271e2f7,0x4d48281aecffa63e07,0x657e69d3586c182ea1,0x77aa0877691b5086b1,0xf5e53ea07a99eb05a7,0x1dff4cb25dc26c1499,0xe75f58606daa580550,0xa27f655a295fa5a157,0xb8ad76a079d755ea0f,0x2500a62d0c17a6a4d5,0x1ad63fbfe1d25f0d5c,0xd1754b758fe1dffd4f,0x7de169c02980cea2a,0xc8035581436c01588b,0xda92202981ffa8a647,0xb084ebd014c5a09b09,0x535efe9ae6e5369409,0xaabd3c719066bcb14d,0x55a8cd823e481ab04b,0x80b015fa058042d53d,0x1c02c00580275c85bf,0xd602780e0718d535c5,0xa9686440581af2a682,0x9436886da1d0ac82be,0xcae428052096b23e50,0xf809e254b8e6a596a1,0x1482bc7b2a16f2319b,0x5e3459a819514f91a0,0x19501d2]) (by decide+kernel)
def stopd9_18:=stops 40 [0xa8af5488bf54b8bf,0x2725f8738fe1cea0bf,0xa5fa31a82fc4e47f50,0xf893a82fc3b47f501d,0x3ea1117ea1716e24e3,0x6ed9413ed9417ea111,0xdb0d297e01415ed941,0x8f98fed87ccbf1a51f,0x4672fc4147f6c20a5f,0xe27c5747f6c2ba5fb6,0x2bdb222ddb222fdb2,0xf0a15c5fb62332bdb0,0xe2c63f8b1ae2fc2847,0x8a3f862ae2fcbfd717,1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_18:stopL9 stopd9_18:=stopg9 (stoph 577 3512 [0xcb0ee7fd29c501604b,0x23784e78a71058effa,0x42a783c5ae2c384e57,0x5794c9c4483fb6a2c,0xf2c0d5a050acc075ce,0xab54ae56895c043601,0x95ff1c4c3b694ba4a1,0x368a385fc8189a9131,0x8a776a515594d10da2,0xa87658189e55e5c6a2,0xc5c2eaed2857010207,0xb26d0a79a78a69118b,0xca026e00aa0013111,0x4cc447e976a8b289ca,0xec00e50802788ab,0x92360faf9b91b5d0ae,0x816200e511b7f6de96,0x88b8205511e810a1d6,0x234001ca07cc03910,0x259d1f74e8545f44af,0x6b0ae400ec22027895,0xe3197f60ca02781548,0x784635d455a94b512b,0xc04f01d290a2027805,0x88bcd385741d6f14df,0x7004f1bfa45099391d,0x20f9a23e9636ac7cc4,0x23074ea76a703f8e37,0xec1131232cbdaf7be,0xa15d847c4c735167c8,0xaf026301db0e64b90,0x218c80b84055401e48,0x48223f602a4608d91d,0x803886e003b01f380e,0x3b0a92a24083f90a25,0x25772dc0e86d2c7480,0x1ac6c01d05600ec1c6,0xeb02501368428eb0b,0x4c754835dcd2314725,0xde12db3b470454ccde,0x42a43a263e7873b081,0xf85829681381ced1d6,0xdc87135455501b800a,0x1b407f1f02900fd04,0x3f75b813803a7a0588,0x9c122d5d55a7d01fa0,0x94004e04244c8a9b80,0x475856fa230270380,0xe4b7c4ab7bc31e080,0x57e005800800dfc058,0x48aa7e1d722e181598,0xa02c03469ccad02002,0x5d4c5e405811040026,0xd144175003a071a28c,0xb0002ea1d8d905d438,0x347d003578143711e0,0x5e1d13ac232f09ba0e,0x1eb8946d5675a8d70b,0xd01621c0edcbd91a14,0x4e253bc77e0a071001,0x7011600740509303ae,0xe0fa058a3c8ef9485d,0xe9d73b0da8e8858c2c,0xa948a99ca93eab8ad5,0x58e03e162040f28eb3,0x5155c07981d1b26d08,0x1fbc7234352a51394,0xd7e43e88d1bf6d00b2,0x2c845540fbe6e39d1,0xc45e42c8086742c409,0x17100ab0150fa5903e,0x438802c80fa2072711,0x4b70fc7daa4b13761c,0x212f5443eeb702c807,0x1641338a273d380b]) (by decide+kernel)
def stopd9_19:=stops 23 [0x15c578698fe1a6b8bf,0xb8b744b89f44b8bf16,0x17e8897cbf00b8af44,0xe88c14bf12b1fc4ad1,0x83fcbf0851fc215117,0x5fa26a72fda95117e8,0x8d1a22fc6247f18944,0x222bd109097e3463f,0xa1bc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_19:stopL9 stopd9_19:=stopg9 (stoph 372 3580 [0x27222029071bfe105,0x80dd00a164874b3824,0x8500a439b0405202ac,0xabfad7abd1ab4e0a1e,0xbc529a6828139129d3,0x8301c161c09c801482,0x439c120e00089958e3,0x1790dd43a1650022c4,0x2c1c0e231311c1a1d1,0x4ee8eac007400d0838,0x2f5ce0f01fc4a8e0e0,0x54f1663e90f4a8e2af,0x808cbd73769a0a757f,0x54f977bd191c222270,0x44e131e404709074a7,0x1e58f8e06843990b2c,0x25000ec039c180e080,0xfa622286ec3c16600,0x7d5ae57a144ec021c8,0x2c708036e929a38505,0x1c2a0270a81db41066,0xde2af817156c33ca1b,0x3ea00b3858e160cbb,0x61d81b80369c2e0873,0xeddf33f5295130826,0xc322c3950261004e18,0x6701ac1c340e1901b1,0xc47c55c02ee386c2b2,0xe1e070e8b4270e0384,0xaba03ce008e0b01ba0,0x9d48c06b04de01ca40,0xb811134aa533d528d7,0xebab4e1f0707056510,0x2d388062d47100b9e9,0x40e210058801d00264,0x403a04feb7f388c1c4,0x9c48316ab4e2416eb5,0x88c5a88d204c55e160,0x701b423e7d1c4a2c05,0x212856375add025e3d,0x7078b74d28a79a813,0x6adfce1a1282640e26,0xb075859e09c55f14cb,0x9c4e3cdadfc96118f9,0x56fe0b2893ea9f9f56,0xb18f05943a691b545b,0x213cb7f05941c5031e,0x71bf96d46cd00e8009,0x1c039d838601c2c075,0x1ce2601f88d1c3e0e,0x760a480740e2ce8e28,0x5c502b200f3c05a000,0x81503ea81cb00d620,0x148af6b93a26f411aa,0x149432de44451af47,0x580e2b0715002481c2,0x717838b80738b41c,0x960719838c81c620e3,0x501e800b44013403c0,0xd6039e01ac80b8c056,0x962046f821d0102c07,0x795a8d7255e65137c0,0x59524f4e7d3a155dd5,0x70a0fc3e508b4110f4,0xe290]) (by decide+kernel)
def stop_d_9:=((((stopd9_0 ++ stopd9_1) ++ (stopd9_2 ++ (stopd9_3 ++ stopd9_4))) ++ ((stopd9_5 ++ stopd9_6) ++ (stopd9_7 ++ (stopd9_8 ++ stopd9_9)))) ++ (((stopd9_10 ++ stopd9_11) ++ (stopd9_12 ++ (stopd9_13 ++ stopd9_14))) ++ ((stopd9_15 ++ stopd9_16) ++ (stopd9_17 ++ (stopd9_18 ++ stopd9_19)))))
theorem stop_l_9:stopL9 stop_d_9:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl9_0 stopl9_1) (LevelN_append stopl9_2 (LevelN_append stopl9_3 stopl9_4))) (LevelN_append (LevelN_append stopl9_5 stopl9_6) (LevelN_append stopl9_7 (LevelN_append stopl9_8 stopl9_9)))) (LevelN_append (LevelN_append (LevelN_append stopl9_10 stopl9_11) (LevelN_append stopl9_12 (LevelN_append stopl9_13 stopl9_14))) (LevelN_append (LevelN_append stopl9_15 stopl9_16) (LevelN_append stopl9_17 (LevelN_append stopl9_18 stopl9_19)))))
def stop_x_9:=toC16 stop_d_9
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_9:783=stop_d_9.length:=by decide+kernel
def stop_d_10:=stops 34 [0x707f903f8478fe907f,0xe587f283fb01fc10ff,0xfe807f943fc01fc80f,0xfcf0fe1063fb81fcd0,0x1bf50fe487f4c3fc41,0x3fbc1fc2647f103f8c,0x43fd81fcc0fe387f58,0x443fae1fdb0fea07f5,0x6f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nl:=783) (nx:=stop_x_9) (stoph 1220 491 [0x691294852df9af49b7,0x4a524088925ba52941,0x63ee8a15ba5294a529,0x496f4cc52243a5da53,0x5d6a4a6956e894a536,0x5c9a44a429b512d3d2,0xea79502b744a528352,0x494a52ea4a5290f652,0x94a5294a4f15bdd2bc,0xca5e4c0a595af92252,0x5695ba25294bb44a60,0x4a26a4a53da40e894a,0x744a5294bfb494a526,0x298ea96925bd89aa08,0x4a5a964220292954a9,0x2d69aea40a5294a529,0x465da442494afe9b74,0x4450d05294b214afd2,0x94a533848912bfd62d,0x5a4899ab1954894a52,0xc5f2912448911326a,0xe41094ab74a5294bb,0x244e320e9b252e0520,0x882894a5292c4f4d17,0x480a8136e87c539b51,0xa52fcd3b3498939632,0x622256896a2ae8e2a4,0x4a5294a529584b4a89,0x43469f8a885644a529,0x97d6b294496a40e9b7,0x44538b591d348d5252,0x469299a4a52ed01212,0xd135a91e90294a5297,0x92481a286936cd26d,0xa3aa921a8529321526,0x527899d889385a88d4,0x72aca6d25294a5294a,0x62774c895a2e28eaa4,0x4a521916d25c508a91,0x744d9113ab74a65aa4,0x3525330be122526ed0,0x6ea9d69e104c950757,0x124baa36e935fa6dd1,0x3ad23275e14946527d,0x6e90ca436924a56e83,0xa528ca31562292abf3,0x7a68564a529a5e9294,0xcc903a40e9b744fea8,0x33554ab14d34927e93,0xab112146952b34c555,0x94a525c8c119278554,0x39e93a7d5ba5294a52,0x9672982885a2968d3a,0x525294e45492a4b0a8,0x529b7d7a9170a4dade,0x54a5b29b8a4a535952,0x5fc89da2f68eba3fe9,0xd514a5294a569442d2,0x52f756ee3d319494ba,0xd46651f5499d2b95ba,0x7c525e1532f044755a,0x88649294db556e7893,0xd4b7d5b6e894a53395,0xa498146fd21b491528,0x9bca25a088da28ead4,0x538a526daa4f2941d2,0x496ca912fed253b5d2,0x5bc5244cff80d29254,0x214d853f9494a53925,0x70d20149752874b3d3,0xa510b8110f45651854,0x1d136e894a5294b426,0x15e29a1ab53c7d6394,0x17b469d5c5488d27f5,0xe669294a48910344c5,0x2ff4d4507726ade15a,0x46d51f548c52874ae5,0x2bc49c7d11144fd189,0x253185225294a4c945,0xc50feecd5bc4b4f3d2,0x1549452a74b6531f4d,0x4c515f46a51d55c152,0xa244e224f4489e4e92,0x9342c05e4adfb6a44b,0xdab6dd1294a6f3310d,0x7e93da5a2981a6929c,0x89bc495b4e3feb54a4,0xa4a5c9add27f6ab70e,0x92608a4ca94eecebcc,0xd13549014c75149092,0xadfd7a4ef6935c9240,0x3754f1d00a6205a946,0x5df526b4a9d2fd4cbd,0xb2a84405133461d22b,0x90e89b744a52ac9613,0x2d3dd56f775f1d7394,0x394a052bd4c4d3454e,0x4de19d473d21949057,0x3351d54a3532d22529,0x9a991a6aa9f6a01404,0xfa4bc948fb522548a5,0x6a8dca3d6917a4bab6,0x137cb016e2246892a2,0xc4d09f95a2431292dd,0x5294ffb48948621323,0x7436e9306525fca8a2,0xe9294e95454805009b,0xca6dea3fa982a77aa2,0x528fca456937a53a98,0x2ea5fc88ea2c28b1a3,0x8da449b25c4e4a795a,0xa740280906a62a9e6a,0xa857434b8d31d4dc53,0x30693045431493fa9c,0x42c05ec885a2528b4a,0x12424948624e4ab74b,0xc4f489866900810949,0x1320140226dd0f8a44,0xd55b5d952581225212,0xd4ec53e7530d50554c,0xf52714ad52e14c8d35,0x4345851a146ed1ef48,0x32540ae1722f844bd1,0x265aa1aa9daac69129,0x4a60ea8c3b51c5009e,0x978af229b6a7829ada,0xa3fe91ba49a940a586,0x451517746dd26dd0f2,0x4c26e49b659cbd910f,0xe22409209f96937131,0x954ad559560521e262,0xea07a8b2a47a01604e,0x7307404a06969c1a7a,0xa92aa4bb74f452531a,0xea2e68c7a39e8f5a43,0x6490d5ab74e7224e8a,0x44d65e6626911a27e5,0x9fcd0102121804901c,0xdd10da4b8d498a69c9,0x3eba3a51a449014826,0xe80941d8e0204201c4,0x500a428baab2ac3ab5,0x99aa762a02a8c8752f,0xa36a8faa48693da522,0x51692f4453501c40c1,0x80e912fcd2253d8789,0x892277f44dba1ed489,0x4bc8092004a03c47cb,0xcaaf6ad4aba2bfea5c,0xa6a13a8c2a54a9bea9,0x59a5d6996a6ae9cea7,0x3ae90ba46a932a53a9,0x899a2b68b7a34a8dea,0x12f276558b097a222e,0xa293f0811123c47c97,0x54df41e9caaf6ad4ab,0x10e753d3506d46152a,0xa959a5d6992a6ae808,0xea3ae909a46a932a53,0x888ca26a8aca2e290d,0x1023e4b09e1532c45c,0x22c0e]) stop_cfg stop_l_9 stop_n_9 rfl (by decide+kernel)
def stop_x_10:=toC16 stop_d_10
set_option maxHeartbeats 0 in
theorem stop_n_10:34=stop_d_10.length:=rfl
def stop_d_11:=stops 1 [63]
set_option maxHeartbeats 0 in
theorem stop_l_11:LevelN true stop_T 11 stop_d_11:=levelStep_fast (nl:=34) (nx:=stop_x_10) (stoph 19 491 [0x94a52b4d252967a929,0x94a5294a52]) stop_cfg stop_l_10 stop_n_10 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 18070748515690755882
def wit : Circuit := ⟨[⟨.or,[2,0]⟩,⟨.or,[2,3]⟩,⟨.or,[0,3]⟩,⟨.and,[6,1]⟩,⟨.and,[9,7]⟩,⟨.and,[3,6]⟩,⟨.not,[10]⟩,⟨.not,[5]⟩,⟨.and,[12,8]⟩,⟨.and,[5,4]⟩,⟨.or,[11,9]⟩,⟨.or,[13,16]⟩,⟨.or,[14,15]⟩,⟨.and,[18,17]⟩],19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 1) (p1 := 33) (p2 := 35) (p3 := 39) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_128118__k14

theorem PEqualNP.Outside.V_meta_128118__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18070748515690755882 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18070748515690755882 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128118__k14.upper, PEqualNP.Outside.V_meta_128118__k14.lower⟩
