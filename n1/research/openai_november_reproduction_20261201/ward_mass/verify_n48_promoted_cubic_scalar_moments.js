#!/usr/bin/env node
// Exact directed positive-integer intervals; endpoints are scaled by 2^512.
const Q=1n<<512n,O=[Q,Q],Z=[0n,0n],I=n=>[BigInt(n)*Q,BigInt(n)*Q],
  ad=(x,y)=>[x[0]+y[0],x[1]+y[1]],
  mu=(x,y)=>[x[0]*y[0]/Q,(x[1]*y[1]+Q-1n)/Q],
  dv=(x,y)=>[x[0]*Q/y[1],(x[1]*Q+y[0]-1n)/y[0]],
  sub1=x=>[Q-x[1],Q-x[0]],fr=(n,d)=>dv(I(n),I(d));
function L(d){
  const x=fr(1,d),xx=mu(x,x);let w=x,z=Z;
  for(let j=0;j<230;j++){z=ad(z,dv(w,I(2*j+1)));w=mu(w,xx);}
  const t=dv(dv(w,I(461)),sub1(xx));
  return mu(I(2),[z[0],z[1]+t[1]]);
}
function conv(x,y){
  const a=Array(x.length+y.length-1).fill(0n),b=a.slice();
  for(let i=0;i<x.length;i++)for(let j=0;j<y.length;j++){
    a[i+j]+=x[i][0]*y[j][0];b[i+j]+=x[i][1]*y[j][1];
  }
  return a.map((v,i)=>[v/Q,(b[i]+Q-1n)/Q]);
}
const beta=ad(mu(I(16),L(3)),mu(I(4),L(2))),b2=mu(beta,beta),
  U=[mu(I(16),b2),mu(I(20),b2)],dU=ad(...U),X=mu(I(8),beta),E=400,F=160;
const ec=[O];
for(let k=1;k<=E;k++)ec.push(dv(mu(ec[k-1],X),I(k)));
let t=dv(mu(ec[E],X),I(E+1));
t=dv(t,sub1(dv(X,I(E+2))));
for(let k=0;k<32;k++)t=dv(t,I(48));
let h=O;
for(let k=47;k<=F+1;k++)h=mu(h,dv(dU,I(4*k*(k+1))));
h=dv(h,sub1(dv(dU,I(4*(F+2)*(F+3)))));
if(t[1]*10n**92n>=1745780n*Q||h[1]*10n**82n>=4329001n*Q)throw Error('tail');
const corr=dv(O,sub1(ad(t,mu(I(2),h))));
const m=[O];
for(let k=0;k<E+2*F+27;k++)m.push(mu(m[k],fr(2*k+3,2*k+6)));
const p=[];
for(let i=0;i<=9;i++){
  let a=O;for(let j=0;j<i;j++)a=dv(a,I(4));
  for(let j=1;j<=i+1;j++)a=dv(a,I(j));
  let u=[a],s=[a];
  for(let j=0;j<F;j++){
    u=conv(u,U).map(x=>dv(x,I(4*(j+1)*(j+i+2))));
    s=u.map((x,k)=>ad(x,s[k]??Z));
  }
  p.push(s);
}
const raw={};
for(let i=0;i<=9;i++)for(let j=i;j<=9;j++){
  const pol=conv(conv(p[i],p[j]),ec);
  for(let a=0;a<=27;a++){
    let lo=0n,hi=0n;
    for(let k=0;k<pol.length;k++){lo+=pol[k][0]*m[k+a][0];hi+=pol[k][1]*m[k+a][1];}
    const val=[lo/Q,(hi+Q-1n)/Q];
    raw[''+i+j+','+a]=[val[0],mu(val,corr)[1]];
  }
}
const ratios={};
for(const [key,x] of Object.entries(raw)){
  const [a,b]=dv(x,raw['00,0']);
  if(a<=0n||(b-a)*10n**78n>=1732n*a)throw Error('width '+key);
  ratios[key]=[a,b];
}
if(Object.keys(ratios).length!==1540)throw Error('count');
function render([a,b],d=68){
  const s=10n**BigInt(d);
  return [a*s/Q,(b*s+Q-1n)/Q].map(n=>{
    const v=n.toString().padStart(d+1,'0');return v.slice(0,-d)+'.'+v.slice(-d);
  });
}
console.log('1540 certified scalar ratios, width/(lower bound) < 1.732e-75');
for(const key of ['00,1','00,2','00,3','01,0','11,0','02,0','99,27'])
  console.log(key,...render(ratios[key]));
if(process.argv.includes('--table'))
  console.log(JSON.stringify(Object.fromEntries(Object.entries(ratios).map(([k,r])=>[k,r.map(String)]))));
