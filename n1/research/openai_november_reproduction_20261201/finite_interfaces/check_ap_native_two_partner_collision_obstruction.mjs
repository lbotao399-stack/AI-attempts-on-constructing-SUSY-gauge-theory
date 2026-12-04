import assert from 'node:assert/strict';
const gcd=(x,y)=>y?gcd(y,x%y):x<0n?-x:x;
const q=(a,b=1)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return [a/g,b/g];};
const add=([a,b],[c,d])=>q(a*d+b*c,b*d);
const sub=([a,b],[c,d])=>q(a*d-b*c,b*d);
const mul=([a,b],[c,d])=>q(a*c,b*d);
const div=([a,b],[c,d])=>q(a*d,b*c);
const pow=([a,b],i)=>q(a**BigInt(i),b**BigInt(i));
const z=q(0),o=q(1);
let n=0;const eq=(x,y)=>{assert.deepStrictEqual(x,y);n++};
const mm=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((v,e,i)=>add(v,mul(e,B[i][j])),z)));
const tr=A=>A.reduce((s,r,i)=>add(s,r[i]),z);
for(let m=3;m<=15;m++)for(let p=1;p<m;p++){
 const r=q(p,m),v=pow(r,2),u=sub(o,v);
 const a=div(add(r,div(o,r)),q(2)), b=sub(div(o,r),r);
 const I=[[o,z],[z,o]],D=[[z,r],[div(o,r),z]],F=[[o,z],[z,v]];
 eq(mm(D,D),I);
 eq(mm(D.map((_,i)=>D.map(row=>row[i])),F),mm(F,D));
 const W=[[z,sub(z,b)],[b,z]]; // i W, so two factors restore minus sign
 eq(sub(mul(a,a),div(mul(b,b),q(4))),o);
 const tv=k=>[[o,z],[z,pow(v,k)]];
 const moments=[div(v,u),div(v,pow(u,2)),div(mul(v,add(o,v)),pow(u,3))];
 for(let L=3;L<=18;L+=3) {
   const M=5*L; let sums=[z,z,z];
   for(let t=1;t<=L;t++){
     const raw=sub(z,tr([tv(M-t),W,tv(t),W].reduce(mm)));
     eq(raw,mul(mul(b,b),add(pow(v,t),pow(v,M-t))));
     for(let k=0;k<=2;k++)sums[k]=add(sums[k],mul(q(t**k),pow(v,t)));
   }
   for(let k=0;k<=2;k++){
    let tail=z;
    for(let j=0;j<=k;j++)tail=add(tail,mul(q(L**(k-j)*(k===2&&j===1?2:1)),moments[j]));
    eq(sums[k],sub(moments[k],mul(pow(v,L),tail)));
   }
 }
}
console.log(n+' exact two-partner AP and collision checks');
