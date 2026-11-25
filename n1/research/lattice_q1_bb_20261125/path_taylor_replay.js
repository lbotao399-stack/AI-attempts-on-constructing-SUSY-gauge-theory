// Exact path Taylor derivatives, through degree three, with one odd variation.
// Endpoint matrices stand for coefficients of a single chosen Grassmann letter.
const I=[1n,0n,0n,1n],Z=I.map(()=>0n);
const add=(a,b)=>a.map((x,i)=>x+b[i]), scale=(a,n)=>a.map(x=>x*n);
const mul=([a,b,c,d],[e,f,h,j])=>[a*e+b*h,a*f+b*j,c*e+d*h,c*f+d*j];
const B=[[1n],[1n,1n],[1n,2n,1n],[1n,3n,3n,1n]];
const factorial=[1n,1n,2n,6n];
const sp=(a,b)=>B.map((row,n)=>row.reduce((z,t,k)=>add(z,scale(mul(a[k],b[n-k]),t)),Z));
const sa=(a,b)=>a.map((x,k)=>add(x,b[k]));
const unit=[I,Z,Z,Z], zero=[Z,Z,Z,Z];
function edge({a,s,u,v}){
  const b=scale(a,s), L=[I,b,mul(b,b),mul(mul(b,b),b)];
  return [L,L.map(x=>scale(add(mul(u,x),mul(x,v)),s))];
}
function evaluate(es){
  let p=unit,t=zero;
  for(const e of es){
    const [l,s]=edge(e);
    [p,t]=[sp(p,l),sa(sp(t,l),sp(p,s))];
  }
  return [p,t];
}
const reverse=es=>es.slice().reverse().map(({a,s,u,v})=>({a,s:-s,u:v,v:u}));
function explicit(es){
  const factors=es.map(edge);
  const result=[B.map(()=>Z),B.map(()=>Z)];
  const seq=(i,remaining,word,den,order)=>{
    if(i===factors.length){
      if(remaining) return;
      const weight=factorial[order]/den;
      const f=word.map((n,j)=>factors[j][0][n]);
      result[0][order]=add(result[0][order],scale(f.reduce(mul,I),weight));
      for(let k=0;k<f.length;k++){
        const h=f.slice();h[k]=factors[k][1][word[k]];
        result[1][order]=add(result[1][order],scale(h.reduce(mul,I),weight));
      }
      return;
    }
    for(let n=0;n<=remaining;n++)seq(i+1,remaining-n,word.concat(n),den*factorial[n],order);
  };
  for(let n=0;n<4;n++)seq(0,n,[],1n,n);
  return result;
}
const equal=(a,b)=>a.flat(Infinity).every((x,i)=>x===b.flat(Infinity)[i]);
const x=(r,k)=>BigInt((r*(k+3)+k*k)%13-6);
const m=(r,o)=>{const a=x(r,o);return [a,x(r,o+1),x(r,o+2),-a]};
for(let r=1;r<=96;r++){
  const es=Array.from({length:5},(_,j)=>({a:m(r,3*j),s:(r+j)%3?1n:-1n,
      u:m(r+17,4*j),v:m(r+17,4*(j+1))}));
  const [p,t]=evaluate(es);
  if(!equal([p,t],explicit(es)))throw Error("replacement "+r);
  if(!equal(evaluate(es.concat(reverse(es))),[unit,zero]))throw Error("reverse "+r);
  if(!equal(evaluate(es.slice(0,2).concat(es[2],reverse([es[2]]),es.slice(2))),[p,t]))throw Error("backtrack "+r);
  const C=es.reduce((a,e)=>add(a,scale(e.a,e.s)),Z);
  let comm=Z;
  for(let j=0;j<es.length;j++)for(let k=j+1;k<es.length;k++){
    const a=scale(es[j].a,es[j].s),b=scale(es[k].a,es[k].s);
    comm=add(comm,add(mul(a,b),scale(mul(b,a),-1n)));
  }
  const tr=a=>a[0]+a[3];
  if(tr(p[3])!==3n*tr(mul(C,comm)))throw Error("cubic "+r);
}
console.log("96 exact paths, explicit replacements, reversal, backtracking, cubic trace");
