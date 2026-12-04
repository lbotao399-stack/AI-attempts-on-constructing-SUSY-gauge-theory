import assert from 'node:assert/strict';
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
const q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return[a/g,b/g];};
const add=([a,b],[c,d])=>q(a*d+b*c,b*d),mul=([a,b],[c,d])=>q(a*c,b*d),neg=([a,b])=>[-a,b],sub=(a,b)=>add(a,neg(b)),div=([a,b],[c,d])=>q(a*d,b*c),sq=x=>mul(x,x),cmp=([a,b],[c,d])=>a*d-b*c;
const sum=x=>x.reduce(add,q(0));
let checks=0;
for(let M=1;M<=6;M++)for(let seed=0;seed<5;seed++){
  const data=Array.from({length:M},(_,i)=>Array.from({length:2},(_,r)=>{
    const N=(i*5+r*7+seed)%13-6;
    const Ds=[3+Math.abs(N)+(i+r+seed)%5,4+Math.abs(N)+(2*i+3*r+seed)%9];
    return {N,Ds};
  }));
  const a=div(sum(data.flatMap(x=>x.flatMap(y=>y.Ds.map(v=>q(v))))),q(4*M));
  const nu=div(sum(data.flatMap(x=>x.map(y=>q(y.N)))),q(2*M));
  const v=div(sum(data.flatMap(x=>x.map(y=>q(Math.abs(y.N))))),q(2*M));
  const L=div(sum(data.map(x=>q(Math.min(...x.map(y=>Math.abs(y.N)))))),q(M));
  const iAng=div(sum(data.flatMap(x=>x.map(({Ds:[d,e]})=>q((d-e)**2,4)))),q(2*M));
  const iRad=sum(data.map(([x,y])=>q((x.Ds[0]+x.Ds[1]-y.Ds[0]-y.Ds[1])**2,16)));
  const law=q(1,4**M);
  let norm=q(0),mean=q(0),second=q(0),baseVar=q(0),fac=q(0);
  for(let t=0;t<4**M;t++){
    const d=[];
    for(let i=0;i<M;i++){const n=(t>>(2*i))&3;d.push(data[i][n>>1].Ds[n&1]);}
    const D=q(d.reduce((x,y)=>x+y,0),M),bias=mul(law,div(D,a));
    const mix=sum(d.map(x=>mul(law,div(q(x,M),a))));
    assert.deepEqual(bias,mix);assert.ok(cmp(D,L)>=0n);
    const Y=div(nu,D),e=sub(D,a);
    norm=add(norm,bias);mean=add(mean,mul(bias,Y));second=add(second,mul(bias,sq(Y)));
    baseVar=add(baseVar,mul(law,sq(e)));fac=add(fac,mul(law,div(sq(e),mul(a,D))));checks+=2;
  }
  assert.deepEqual(norm,q(1));assert.deepEqual(mean,div(nu,a));
  assert.deepEqual(sub(second,sq(mean)),mul(sq(mean),fac));
  assert.deepEqual(baseVar,add(div(iAng,q(M)),div(iRad,q(M*M))));
  const B=sum(data.map(([x,y])=>q(Math.abs(Math.abs(x.N)-Math.abs(y.N)))));
  assert.ok(cmp(L,sub(v,div(B,q(M))))>=0n);
  if(L[0]>0n)assert.ok(cmp(fac,div(baseVar,mul(a,L)))<=0n);
  checks+=6;
}
console.log(checks+" exact stratified radial lift checks");