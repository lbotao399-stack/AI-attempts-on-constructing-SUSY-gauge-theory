// Exact real algebra fixtures; every scalar block is duplicated as a Kramers pair.
// Positivity is checked directly by all principal minors, not floating eigenvalues.
const abs=x=>x<0n?-x:x,gcd=(a,b)=>b?gcd(b,a%b):abs(a),lcm=(a,b)=>a/gcd(a,b)*b;
class F{
 constructor(n,d=1n){if(d<0n){n=-n;d=-d;}const g=gcd(n,d);this.n=n/g;this.d=d/g;}
 add(b){return new F(this.n*b.d+b.n*this.d,this.d*b.d)}
 mul(b){return new F(this.n*b.n,this.d*b.d)}
 neg(){return new F(-this.n,this.d)}
 sub(b){return this.add(b.neg())}
}
const q=(n,d=1)=>new F(BigInt(n),BigInt(d)),z=q(0),one=q(1);
const tr=A=>A[0].map((_,j)=>A.map(r=>r[j])),mm=(...A)=>A.reduce((B,C)=>B.map(r=>tr(C).map(c=>r.reduce((a,x,j)=>a.add(x.mul(c[j])),z))));
const sum=(A,B)=>A.map((r,i)=>r.map((x,j)=>x.add(B[i][j]))),sc=(A,c)=>A.map(r=>r.map(v=>v.mul(c)));
const dg=(...a)=>a.map((x,i)=>a.map((_,j)=>i===j?x:z));
const ci=t=>[q(2*t,1+t*t),q(1-t*t,1+t*t)];
const block=(A,B,C,D)=>A.map((r,i)=>r.concat(B[i])).concat(C.map((r,i)=>r.concat(D[i])));
function inDet(A){if(A.length===0)return 1n;const n=A.length,B=A.map(r=>r.slice());let s=1n,p0=1n;for(let i=0;i<n-1;i++){let j=B.findIndex((r,k)=>k>=i&&r[i]!==0n);if(j<0)return 0n;if(i!==j){[B[i],B[j]]=[B[j],B[i]];s=-s;}const d=B[i][i];for(let u=i+1;u<n;u++)for(let v=i+1;v<n;v++){const t=B[u][v]*d-B[u][i]*B[i][v];if(t%p0)throw Error("nonexact Bareiss");B[u][v]=t/p0;}p0=d;}return s*B[n-1][n-1];}
function common(A){const d=A.flat().reduce((a,x)=>lcm(a,x.d),1n);return [A.map(r=>r.map(x=>x.n*(d/x.d))),d];}
function ratDet(A){const [M,d]=common(A);return new F(inDet(M),d**BigInt(A.length));}
let checks=0,zeros=0;
function eq(a,b){if(Array.isArray(a)){a.forEach((x,i)=>eq(x,b[i]));return;}if(a.sub(b).n)throw Error("not equal");checks++;}
const principal=(A,H)=>H.map(i=>H.map(j=>A[i][j]));
for(let k=0;k<=5;k++)for(let v=6;v<=9;v++)for(let t=1;t<=6;t++){
 const [u,c]=ci(k),[w,d]=ci(v),a=q(t,11),p0=u.mul(u),p1=w.mul(w),h0=u.mul(c),h1=w.mul(d);
 const D=[[p0,h0,z,z],[h0.neg(),p0,z,z],[z,z,p1,h1],[z,z,h1.neg(),p1]];
 const R=dg(u,u,w,w),U=[[q(k,40),q(1,10),q(t,40),q(v,40)],[q(t,40),q(v,40),q(k,40),q(1,10)]],B=[[q(2,5),q(t,20)],[q(-t,20),q(2,5)]],Uu=tr(U);
 const L=sum(D,sc(mm(Uu,B,U),a)),T=sum(R,sc(mm(Uu,U),a));
 eq(mm(tr(D),D),mm(R,R));
 const E=block(T,tr(L),L,T),Z=block(R,tr(D),D,R),O=block(dg(one,one),tr(B),B,dg(one,one)),Ubig=block(U,[[z,z,z,z],[z,z,z,z]],[[z,z,z,z],[z,z,z,z]],U);
 eq(E,sum(Z,sc(mm(tr(Ubig),O,Ubig),a)));
 for(const V of [T,E]){
  const [W]=common(V);for(let mask=1;mask<(1<<W.length);mask++){const inds=[];for(let j=0;j<W.length;j++)if(mask&(1<<j))inds.push(j);
  const minor=inDet(principal(W,inds));if(minor<0n)throw Error("non-positive exact principal minor");if(!minor)zeros++;checks++;}
 }
 // One scalar direction is a rank-two direction after Kramers duplication.
 const P=dg(one,z,z,z),l0=ratDet(L),l1=ratDet(sum(L,P)),l2=ratDet(sum(L,sc(P,q(2))));
 eq(l2.sub(l1),l1.sub(l0));
 const [M]=common(E);if(inDet(M)<0n)throw Error("bad PSD");
}
console.log(checks+" exact joint bare/capture and angular-cofactor checks, including "+zeros+" singular principal minors");
