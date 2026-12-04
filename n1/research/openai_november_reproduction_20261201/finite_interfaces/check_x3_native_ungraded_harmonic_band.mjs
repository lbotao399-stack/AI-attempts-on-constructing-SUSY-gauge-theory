const R=(a,b=1)=>[BigInt(a),BigInt(b)],add=([a,b],[c,d])=>[a*d+b*c,b*d],mul=([a,b],[c,d])=>[a*c,b*d],div=([a,b],[c,d])=>[a*d,b*c],sub=([a,b],[c,d])=>[a*d-b*c,b*d],cmp=([a,b],[c,d])=>a*d-b*c;
const sq=z=>mul(z,z),Z=R(0),one=R(1),half=R(1,2),two=R(2),mmin=(a,b)=>cmp(a,b)>0n?b:a;
let state=20261204,check=0,positive=0;
const rnd=n=>((state=(Math.imul(state,1664525)+1013904223)>>>0)>>>8)%n;
for(let run=0;run<2048;run++){
 const n=2+rnd(5),m=2+rnd(5);
 const raw=Array.from({length:n+m},()=>1+rnd(70));
 if(run%8===0){raw[0]=900;raw[n]=880}
 const norm=raw.reduce((a,b)=>a+b,0),w=raw.map(v=>R(v,norm));
 const c=R(2+rnd(39),2),h=div(mul(two,c),sq(add(one,c)));
 let U=Z,B=Z,low=Z, Q=Z;
 for(const v of w)Q=add(Q,mul(v,sq(v)));
 for(let i=0;i<n;i++)for(let j=n;j<n+m;j++){
  const x=w[i],y=w[j],a=R(run%8===0?(i===0&&j===n?1:0):rnd(10));
  const A=add(x,y), H=div(mul(two,mul(x,y)),A);
  const inBand=cmp(x,mul(c,y))<=0n&&cmp(y,mul(c,x))<=0n;
  if(!inBand && cmp(H,h)>0n)throw Error("offband harmonic");
  const u=mul(A,a); U=add(U,u);B=add(B,mul(H,u));if(inBand)low=add(low,mul(mul(H,u),mul(half,A)));check++;
 }
 if(cmp(U,Z)===0n)continue;
 const r=div(B,U),p=cmp(h,R(1,4))<=0n?mul(R(4),h):div(R(1,4),sub(half,h));
 const mrg=sub(r,h),phi=cmp(mrg,Z)<=0n?Z:cmp(h,R(1,4))<=0n&&cmp(r,mul(two,h))>=0n?sq(r):mul(p,mrg);
 if(cmp(low,mul(U,phi))<0n)throw Error("convex envelope");
 if(cmp(phi,Z)>0n)positive++;
 ++check;
 const bPlus=w.slice(0,n).reduce((x,y)=>cmp(x,y)>0n?x:y),bMinus=w.slice(n).reduce((x,y)=>cmp(x,y)>0n?x:y);
 if(cmp(r,div(mul(two,mul(bPlus,bMinus)),add(bPlus,bMinus)))>0n)throw Error("top pair harmonic bound");
 ++check;
 if(cmp(r,R(3,8))>0n){
  const E=sub(one,mul(two,r));
  if(cmp(mmin(bPlus,bMinus),E)<=0n)throw Error("top isolation");
  if(cmp(mul(two,mul(E,sub(one,E))),r)>=0n)throw Error("excited margin");
  check+=2;
 }
 }
 if(!positive)throw Error("no positive case"); console.log({check,positive});
