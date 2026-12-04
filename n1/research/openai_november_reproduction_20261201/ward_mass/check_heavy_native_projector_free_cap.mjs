const F=(a,b=1)=>[BigInt(a),BigInt(b)],add=([a,b],[c,d])=>[a*d+b*c,b*d],mul=([a,b],[c,d])=>[a*c,b*d],scale=([a,b],c,d=1)=>[a*BigInt(c),b*BigInt(d)],cmp=([a,b],[c,d])=>a*d-b*c;
const N=18150,J=8;
const lo=F(1433,200),hi=F(1434,200);
function ib(d,t){
 let p=F(1);for(let k=1;k<=d;k++)p=scale(mul(p,t),1,k);
 let sum=p,k=0;
 for(;k<27;k++){p=scale(mul(p,mul(t,t)),1,(k+1)*(k+d+1));sum=add(sum,p);}
 p=scale(mul(p,mul(t,t)),1,(k+1)*(k+d+1));
 return [sum,add(sum,scale(p,10,9))];
}
let z=0;
for(let d=1;d<=8;d++){
 if(cmp(scale(ib(d+1,hi)[1],N+(d+1)**2),scale(ib(d,lo)[0],N+d*d))>=0n)throw Error("practical cap ratio sequence");
 z++;
}
for(let d=9;d<500;d++){
 if(cmp(F(1434*(d+1),200*d*d),F(1))>=0n)throw Error("simple native post-band ratio");
 z++;
}
let seed=112n;const rng=()=>{seed=(1664525n*seed+1013904223n)%4294967296n;return Number(seed%50n)};
for(let j=0;j<9000;j++){
 let F0=F(0),H=F(0),T=F(0);
 for(let k=0;k<3;k++){
  const d=1+rng(),w=F(rng()); F0=add(F0,w);H=add(H,scale(w,d*d,81+d*d));if(d>=9)T=add(T,w);
 }
 const minus=([a,b])=>[-a,b];
 if(cmp(scale(add(H,minus(scale(F0,1,82))),41,20),T)<0n)throw Error("sharp projected Green law");
 z++;
}
const P=([a,b])=>Number(a*10n**16n/b)/1e16;
const rat=(d,t,k)=>scale(ib(d,t)[k],2*(N+d*d),36**4*N*(k?1433:1434),);
for(const d of [1,9]) console.log(d,[P(scale(rat(d,lo,0),100)),P(scale(rat(d,hi,1),100))]);
for(const [d, l, u] of [[1,F(142473,10000000),F(144,10000)],[9,F(8746,10000000),F(886,1000000)]]){
 if(cmp(scale(rat(d,lo,0),100),l)<=0n||cmp(scale(rat(d,hi,1),100),u)>=0n)throw Error("native outward endpoint bounds");z+=2;
}
console.log(z + " exact finite monotonicity and projector-free Green checks");