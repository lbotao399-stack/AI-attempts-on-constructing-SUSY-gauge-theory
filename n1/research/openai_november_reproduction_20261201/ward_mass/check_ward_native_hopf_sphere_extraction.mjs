import assert from 'node:assert/strict';
const p=65537,I=256;
const mod=x=>((x%p)+p)%p, mul=(a,b)=>a*b%p;
const pow=(x,n)=>{let a=1;while(n){if(n&1)a=mul(a,x);x=mul(x,x);n>>=1;}return a;};
const inv=x=>{assert.ok(x);return pow(x,p-2);};
const div=(x,y)=>mul(mod(x),inv(y));
const ex=a=>a%2?(a+1)/2:-(a/2);
const freq=a=>Math.ceil(a/2);
const V=(arr,x)=>{let b=0;for(let j=arr.length-1;j>=0;j--)b=mod(mul(b,x)+arr[j]);return b;};
const circ=t=>div(1+I*t,mod(1-I*t));
const xy=Array.from({length:53},(_,j)=>circ(j+1));
const zw=Array.from({length:53},(_,j)=>circ(j+67));
const u=Array.from({length:14},(_,j)=>div(j+1,111));
const rs=u.map(t=>{let z=mul(t,t);return [div(1-z,1+z),div(t+t,1+z)];});
assert.equal(new Set(xy).size,53);assert.equal(new Set(zw).size,53);
assert.equal(new Set(rs.map(([r])=>mul(r,r))).size,14);
assert.equal(mul(I,I),p-1);
function axis(nodes){
 const ls=[], coeff=[], table=[], inverseDiagonal=[];
 let poly=[1];
 for(let a=0;a<nodes.length;a++){
  const shift=Math.floor(a/2);
  const power=nodes.map(x=>pow(inv(x),shift));
  ls[a]=nodes.map((z,j)=>mul(V(poly,z),power[j]));
  coeff[a]=Array.from({length:a+1},(_,i)=>poly[ex(i)+shift]||0);
  inverseDiagonal[a]=inv(ls[a][a]);
  table[a]=nodes.map(x=>ex(a)<0?pow(inv(x),-ex(a)):pow(x,ex(a)));
  let y=Array(a+2).fill(0);
  poly.forEach((x,i)=>{y[i]=mod(y[i]-mul(x,nodes[a]));y[i+1]=mod(y[i+1]+x);});
  poly=y;
 }
 return {ls,coeff,table,inverseDiagonal};
}
const A=axis(xy),B=axis(zw);
const prefix=(v,A)=>v.reduce((out,x,k)=>{for(let a=0;a<k;a++)x=mod(x-mul(out[a],A.ls[a][k]));
  out.push(mul(x,A.inverseDiagonal[k]));return out;},[]);
const toFourier=(v,A)=>v.reduce((out,x,k)=>{for(let a=0;a<=k;a++)out[a]=mod(out[a]+mul(x,A.coeff[k][a]));return out;},v.map(()=>0));
const angular=(grid,D)=>{
 const xn=grid.map(v=>prefix(v,A));
 const yn=Array.from({length:2*D+1},(_,a)=>{
  const col=Array.from({length:2*(D-freq(a))+1},(_,b)=>xn[b][a]);
  return prefix(col,B);
 });
 const xf=Array.from({length:2*D+1},(_,b)=>toFourier(Array.from({length:2*(D-freq(b))+1},(_,a)=>yn[a][b]),A));
 return Array.from({length:2*D+1},(_,a)=>toFourier(Array.from({length:2*(D-freq(a))+1},(_,b)=>xf[b][a]),B));
};
const newton=(coeff,ts,x)=>{
 let f=0,u=1;for(let k=0;k<coeff.length;k++){f=mod(f+mul(u,coeff[k]));u=mul(u,mod(x-ts[k]));}
 return [f,u];
};
const modes=d=>Array.from({length:2*d+1},(_,a)=>Array.from({length:2*(d-freq(a))+1},()=>[]));
let checks=0;
function run(d,H){
 let count=0;const interp=modes(d),ts=[];
 const evalPrepared=(a,b,terms)=>terms.reduce((z,[i,j,c])=>mod(z+mul(c,mul(A.table[i][a],B.table[j][b]))),0);
 function prep(r,s,completed){const t=mul(r,r),out=[];for(let i=0;i<H.length;i++)for(let j=0;j<H[i].length;j++){
  const f=completed?((freq(i)+freq(j)>d-2*completed)?newton(interp[i][j],ts,t)[0]:0):V(H[i][j],t);
  const c=mul(f,mul(pow(r,freq(i)),pow(s,freq(j))));if(c)out.push([i,j,c]);
 }return out;}
 for(let j=0;2*j<=d;j++){
  const D=d-2*j,[r,s]=rs[j],t=mul(r,r),whole=prep(r,s,0),done=j?prep(r,s,j):[];
  const grid=Array.from({length:2*D+1},(_,b)=>Array.from({length:2*(D-freq(b))+1},(_,a)=>{
   count++;return mod(evalPrepared(a,b,whole)-evalPrepared(a,b,done));
  }));
  const cf=angular(grid,D);
  for(let a=0;a<cf.length;a++)for(let b=0;b<cf[a].length;b++){
   const value=div(cf[a][b],mul(pow(r,freq(a)),pow(s,freq(b))));
   const [old,nw]=newton(interp[a][b],ts,t);
   interp[a][b].push(div(value-old,nw));
  }
  ts.push(t);
 }
 assert.equal(count,(d+1)*(d+2)*(2*d+3)/6);checks++;
 for(let a=0;a<H.length;a++)for(let b=0;b<H[a].length;b++){
  const k=Math.floor((d-freq(a)-freq(b))/2);
  assert.equal(interp[a][b].length,k+1);checks++;
  // k+1 held-out distinct radii suffice, and one extra cross-check.
  for(let i=0;i<k+2;i++){const t=477+23*i;
   assert.equal(newton(interp[a][b],ts,t)[0],V(H[a][b],t));checks++;
  }
 }
 return count;
}
let seed=271;
const rand=()=>seed=mod(259*seed+123);
for(let d=0;d<=11;d++){
 const H=modes(d);
 for(let a=0;a<H.length;a++)for(let b=0;b<H[a].length;b++)
  H[a][b]=Array.from({length:1+Math.floor((d-freq(a)-freq(b))/2)},rand);
 run(d,H);
}
const d=26,H=modes(d);
for(let i=0;i<48;i++){
 const a=rand()%53,b=rand()%H[a].length;
 H[a][b]=Array.from({length:1+Math.floor((d-freq(a)-freq(b))/2)},rand);
}
const sampleCount=run(d,H);
assert.equal(sampleCount,6930);
console.log({sampleCount,checks,replay:'65537, dense degrees 0–11 and sparse degree 26'});
