import assert from "node:assert/strict";
const abs=a=>a<0n?-a:a;
function gcd(a,b){a=abs(a);b=abs(b);while(b){const t=a%b;a=b;b=t;}return a||1n;}
function q(a,b=1n){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}if(!b)throw Error("zero");let d=gcd(a,b);return [a/d,b/d];}
const t=(a,b)=>q(a[0]*b[0],a[1]*b[1]),d=(a,b)=>q(a[0]*b[1],a[1]*b[0]),s=(a,b)=>q(a[0]*b[1]-a[1]*b[0],a[1]*b[1]),a=(x,y)=>s(x,[-y[0],y[1]]);
const le=(a,b)=>a[0]*b[1]<=a[1]*b[0], eq=(a,b)=>le(a,b)&&le(b,a);
const z=q(0),o=q(1), two=q(2),four=q(4);
let count=0;
for(let m=1;m<=40;m++)for(let n=2*m;n<=2*m+37;n++){
 const x=q(m,n),u=t(x,x), poly=l=>a(s(t(l,l),t(a(two,u),l)),u);
 const lo=d(u,a(two,u)), hi=d(u,two);
 assert(le(z,poly(lo)));count++;
 assert(le(poly(hi),z));count++;
 const wlo=d(u,a(four,u)), yhi=d(u,t(s(two,hi),s(two,hi))), whi=d(yhi,a(o,yhi));
 assert(le(d(u,q(5)),wlo));count++;
 assert(le(whi,u));count++;
 const cap=a(two,u);
 assert(le(t(hi,two),u));count++;
 assert(le(cap,q(9,4)));count++;
 // For the root λ_- of 4B, r=λ_-/4 and b=v have r/v in [1/9,1/8].
 const rmin=d(lo,four),rmax=d(hi,four);
 assert(le(q(1,9),d(rmin,u))&&le(d(rmax,u),q(1,8)));count++;
}
const M=(a,b)=>a.map(row=>b[0].map((_,j)=>row.reduce((x,c,k)=>aAdd(x,t(c,b[k][j])),z)));
const aAdd=a, diag=(x,y)=>[[x,z],[z,y]], tr=A=>[[A[0][0],A[1][0]],[A[0][1],A[1][1]]];
for(let j=1;j<=35;j++)for(let k=1;k<=21;k++){
 const e=q(j,j+k+1),den=a(o,t(e,e)), c=d(s(o,t(e,e)),den), ss=d(t(two,e),den);
 const O=[[c,ss],[q(-ss[0],ss[1]),c]], A=diag(q(1,8),q(2,3));
 const L=M(M(O,diag(q(2),q(7))),tr(O)), E=diag(o,z), P=M(M(O,diag(o,z)),tr(O)),
  AP=M(A,P),LP=M(L,P), XP=M(E,P), term=M(E,AP.map((r,i)=>r.map((x,h)=>s(x,LP[i][h]))));
 for(let i=0;i<2;i++)for(let h=0;h<2;h++){assert(eq(term[i][h],t(s(q(1,8),q(2)),XP[i][h])));count++;}
}
console.log(count+" exact local-weight obstruction and projected Sylvester assertions");
