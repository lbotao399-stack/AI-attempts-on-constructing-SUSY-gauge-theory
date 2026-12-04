// Exact directed flat N36 calculation, original unshifted Wilson energy.
const S=10n**40n, iv=(a,b=a)=>[a,b], I=n=>iv(BigInt(n)*S), Z=I(0), O=I(1);
const floor=(a,b)=>{if(b<0n)return floor(-a,-b);let q=a/b;return a%b<0n?q-1n:q};
const ceil=(a,b)=>-floor(-a,b);
const min=a=>a.reduce((x,y)=>x<y?x:y), max=a=>a.reduce((x,y)=>x>y?x:y);
const R=(a,b)=>iv(floor(BigInt(a)*S,BigInt(b)),ceil(BigInt(a)*S,BigInt(b)));
const add=([a,b],[c,d])=>iv(a+c,b+d), neg=([a,b])=>iv(-b,-a), sub=(a,b)=>add(a,neg(b));
const mul=([a,b],[c,d])=>{const v=[a*c,a*d,b*c,b*d];return iv(floor(min(v),S),ceil(max(v),S))};
const div=([a,b],[c,d])=>{if(c<=0n)throw Error("den");const v=[[a,c],[a,d],[b,c],[b,d]];return iv(min(v.map(([x,y])=>floor(x*S,y))),max(v.map(([x,y])=>ceil(x*S,y))))};
const pow=(a,n)=>{let x=O;for(let i=0;i<n;i++)x=mul(x,a);return x};
const isqrt=n=>{if(n<0n)throw Error("sqrt");if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const y=(x+n/x)>>1n;if(y>=x)return x;x=y;}};
const sqrt=([a,b])=>iv(isqrt(max([0n,a])*S),isqrt(b*S)+1n);
const intersect=([a,b],[c,d])=>iv(max([a,c]),min([b,d]));
function atanRec(d) {
 let y=Z;
 for(let i=0;i<44;i++) y=add(y,R(i%2?-1:1,BigInt(2*i+1)*BigInt(d)**BigInt(2*i+1)));
 let u=R(1,89n*BigInt(d)**89n)[1];return add(y,iv(0n,u));
}
const pi=sub(mul(I(16),atanRec(5)),mul(I(4),atanRec(239)));
function cs(x){
 const xx=mul(x,x);let t=O,y=O;
 for(let i=1;i<=45;i++){t=div(mul(t,xx),I((2*i-1)*(2*i)));y=add(y,i%2?neg(t):t);}
 const e=div(mul(t,xx),I(91*92))[1];
 return intersect(add(y,iv(0n,e)),iv(-S,S));
}
const cos=Array.from({length:19},(_,k)=>k===0?O:k===18?I(-1):cs(mul(pi,R(k,18))));
const sin2=cos.map(c=>intersect(sub(O,mul(c,c)),iv(0n,S)));
const mult=i=>i===0||i===18?1:2;

const qlo=R(1,50),qhi=R(11,20), multp=(p,q)=>{const f=Array.from({length:p.length+q.length-1},()=>Z);p.forEach((a,i)=>q.forEach((b,j)=>f[i+j]=add(f[i+j],mul(a,b))));return f;};
let P=[Z,Z,O];
for(const f of [[O,I(-2),O],[neg(qlo),add(O,pow(qlo,2)),neg(qlo)],[neg(qhi),add(O,pow(qhi,2)),neg(qhi)]])P=multp(P,f);
P=P.map(x=>mul(x,div(I(-64),pow(sub(qhi,qlo),2))));
const ct=P.slice(0,6);ct[5]=div(ct[5],I(2));
const contrast=g=>ct.reduce((s,c,i)=>add(s,mul(c,g[i])),Z);
function compute(m){
 const clocks=[3,6,9,12,15,18];const vals=Array.from({length:37},()=>Z);
 const targets=clocks.flatMap(j=>[j-1,j,j+1]);
 for(let x=0;x<=18;x++)for(let y=0;y<=18;y++)for(let z=0;z<=18;z++){
  const u=sub(add(m,I(3)),add(add(cos[x],cos[y]),cos[z])), w=add(O,u);
  const E=add(O,div(add(mul(u,u),add(add(sin2[x],sin2[y]),sin2[z])),mul(I(2),w)));
  const r=x===0&&y===0&&z===0&&m[0]===0n&&m[1]===0n?O:intersect(div(O,add(E,sqrt(sub(mul(E,E),O)))),iv(0n,S));
  const p=[O];for(let j=1;j<=36;j++)p.push(mul(p.at(-1),r));
  const weight=I(mult(x)*mult(y)*mult(z));
  for(const j of targets)vals[j]=add(vals[j],mul(weight,div(add(p[j],p[36-j]),add(O,p[36]))));
 }
 for(const j of targets)vals[j]=pow(div(vals[j],I(36**3)),3);
 const a=j=>div(add(add(vals[j-1],mul(I(2),vals[j])),vals[j+1]),I(4));
 const g=clocks.map(a), raw=contrast(g), dual=div(raw,g[0]);
 if(dual[0]<=R(2,10n**7n)[1])throw Error("flat dual not certified");
 console.log(JSON.stringify({g,raw,dual},(_,x)=>typeof x==="bigint"?String(x):x));
}
compute(I(0));compute(R(-1,2592));compute(R(1,2592));
const expNeg=x=>{
 let t=O,p=O;
 for(let i=1;i<=90;i++){t=div(mul(t,x),I(i));p=add(p,t);}
 const rate=div(x,I(91));
 if(rate[1]>=S)throw Error("exp tail ratio");
 return div(O,add(p,iv(0n,div(mul(t,rate),sub(O,rate))[1])));
};
function continuum(){
 const freq=new Map();
 for(let x=-12;x<=12;x++)for(let y=-12;y<=12;y++)for(let z=-12;z<=12;z++){
  const k=x*x+y*y+z*z;freq.set(k,(freq.get(k)??0)+1);
 }
 const base=[R(5,3),I(2),I(4),I(8),I(8),I(8)];
 let L=Array(6).fill(Z);
 for(const [k,w] of freq.entries()){
  const x=k===0?O:expNeg(mul(mul(pi,R(1,6)),sqrt(I(k)))), den=add(O,pow(x,12));
  for(let i=0;i<6;i++)L[i]=add(L[i],mul(I(w),div(add(pow(x,i+1),pow(x,11-i)),den)));
 }
 L=L.map((x,i)=>{
   if(expNeg(mul(pi,R(i+1,6)))[1]>=div(O,base[i])[0])throw Error("failed shell base");
   const ratio=div(R(24*14**2+2,24*13**2+2),base[i]);
   const cap=div(div(I(2*(24*13**2+2)),pow(base[i],13)),sub(O,ratio));
   return add(x,iv(0n,cap[1]));
 });
 const g=L.map(x=>pow(x,3)), raw=contrast(g), dual=div(raw,g[0]);
 if(dual[0]<=R(14,100000)[1])throw Error("continuum dual not certified");
 console.log(JSON.stringify({limG:g,limRaw:raw,limDual:dual},(_,x)=>typeof x==="bigint"?String(x):x));
}
continuum();

// Independent exact interval witness for many x in the positive compact band.
function evalp(x){let y=Z;for(let i=P.length-1;i>=0;i--)y=add(P[i],mul(y,x));return y;}
let checks=0;
for(let n=2;n<=55;n++)for(let k=0;k<=n;k++){
 const x=R(k,n), reflect=ct.reduce((y,c,i)=>add(y,mul(c,add(pow(x,i),pow(x,10-i)))),Z), value=evalp(x);
 if(intersect(reflect,value)[1]<intersect(reflect,value)[0])throw Error("palindrome clock mismatch");
 if((50*k<=n||20*k>=11*n)&&value[0]>0n)throw Error("outside contrast");
 if(value[0]>add(O,pow(x,10))[1])throw Error("inside cap");
 checks+=3;
}
console.log(checks+" exact AP polynomial interval checks");
