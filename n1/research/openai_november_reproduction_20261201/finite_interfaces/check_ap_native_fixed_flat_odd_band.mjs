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
function compute(m){
 const vals=Array.from({length:37},()=>Z);
 const targets=[11,12,13,14,15,16,17,18,19];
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
 const [M0,M1,M2]=[a(18),a(15),a(12)];
 const qL=R(21,20),qU=I(5),Q=sub(mul(add(qL,qU),M1),add(mul(R(1,2),M2),mul(add(mul(qL,qU),R(1,2)),M0)));
 const band=div(mul(I(4),Q),pow(sub(qU,qL),2));
 if(M0[0]<=0n||Q[0]<=R(36,10n**15n)[1]||band[0]<=R(9,10n**15n)[1])throw Error("band not certified");
 console.log(JSON.stringify({M0,M1,M2,Q,band},(_,x)=>typeof x==="bigint"?String(x):x));
}
compute(I(0));compute(R(-1,2592));compute(R(1,2592));

function continuumMassless(){
 const freqs=new Map(); 
 for(let x=-12;x<=12;x++)for(let y=-12;y<=12;y++)for(let z=-12;z<=12;z++){
  const k=x*x+y*y+z*z; freqs.set(k,(freqs.get(k)??0)+1);
 }
 // e^{-2π |n|/12}; the remaining positive Taylor tail is bounded geometrically.
 const expNeg=x=>{
  let t=O, p=O;
  for(let i=1;i<=90;i++){t=div(mul(t,x),I(i));p=add(p,t)}
  const rat=div(x,I(91));
  if(rat[1]>=S)throw Error("tail ratio");
  const rem=div(mul(t,rat),sub(O,rat))[1]; 
  return div(O,add(p,iv(0n,rem)))
 };
 // e^{2π/3}>8 by lower Taylor bound.
 let t=O,p=O;const pi2o3=mul(pi,R(2,3));
 for(let j=1;j<=14;j++){t=div(mul(t,pi2o3),I(j));p=add(p,t);}
 if(p[0]<=8n*S)throw Error("tail rate");
 const tail=R(12n*(24n*13n**2n+2n),5n*8n**13n)[1];
 const U=[Z,Z,Z];
 for(const [k,w] of freqs.entries()){
  const b=k===0?O:expNeg(mul(mul(pi,R(1,6)),sqrt(I(k))));
  const den=add(O,pow(b,12));
  for(let i=0;i<3;i++){const j=6-i;U[i]=add(U[i],mul(I(w),div(add(pow(b,j),pow(b,12-j)),den)))}
 }
 const [M0,M1,M2]=U.map(x=>pow(add(x,iv(0n,tail)),3));
 const qL=R(21,20),qU=I(5),Q=sub(mul(add(qL,qU),M1),add(mul(R(1,2),M2),mul(add(mul(qL,qU),R(1,2)),M0)));
 const band=div(mul(I(4),Q),pow(sub(qU,qL),2));
 if(Q[0]<=R(542,100)[1]||Q[1]>=R(543,100)[0]||band[0]<=R(138,100)[1])throw Error("continuum Q not certified");
 console.log(JSON.stringify({limit:[M0,M1,M2],Q,band},(_,x)=>typeof x==="bigint"?String(x):x));
}
continuumMassless();
