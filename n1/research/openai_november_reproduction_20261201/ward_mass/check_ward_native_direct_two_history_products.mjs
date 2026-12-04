import assert from 'node:assert/strict';
const dot=(x,y)=>x.reduce((s,v,i)=>s+v*y[i],0n);
const mat=(M,x)=>M.map(r=>dot(r,x));
const bil=(x,M,y)=>dot(x,mat(M,y));
const mm=(A,B)=>A.map(r=>B[0].map((_,j)=>dot(r,B.map(row=>row[j]))));
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const q=(a,b)=>{const g=gcd(a,b);return [a/g,b/g];};
const plus=([a,b],[c,d])=>q(a*d+b*c,b*d);
const eq=(x,y)=>assert.deepStrictEqual(x,y);
let checks=0;
const test=(rows,M)=>{
  const l=BigInt(rows.length), s=rows[0].map((_,j)=>rows.reduce((t,x)=>t+x[j],0n));
  const C=s.map((a,i)=>s.map((b,j)=>l*rows.reduce((t,x)=>t+x[i]*x[j],0n)-a*b));
  const B=mm(M,C), trace=B.reduce((t,r,i)=>t+r.reduce((v,b,j)=>v+b*B[j][i],0n),0n);
  const m=bil(s,M,s), native=q(m,l*l), vlin=bil(mat(M,s),C,mat(M,s));
  for(let n=2n;n<=6n;n++){
    let total=0n,sumsq=0n, ss=0n, cnt=0n;
    const loop=xs=>{
      if(xs.length<Number(n)){for(const r of rows)loop([...xs,r]);return;}
      const v=xs[0].map((_,j)=>xs.reduce((t,x)=>t+x[j],0n));
      const self=xs.reduce((t,x)=>t+bil(x,M,x),0n);
      const x=bil(v,M,v)-self;
      const brute=xs.reduce((t,u,i)=>t+xs.reduce((z,w,j)=>z+(i===j?0n:bil(u,M,w)),0n),0n);
      eq(x,brute);checks++;
      total+=x;sumsq+=x*x;ss+=bil(v,M,v);cnt++;
    };
    loop([]);
    const r=n*(n-1n);
    eq(q(total,cnt*r),native);checks++;
    eq(q(sumsq*cnt-total*total,(cnt*r)**2n),plus(q(4n*vlin,n*l**4n),q(2n*trace,r*l**4n)));checks++;
    eq(q(ss,cnt*n*n),plus(native,q(C.reduce((z,row,i)=>z+dot(row,M[i]),0n),n*l*l)));checks++;
  }
  return native;
};
const M=[[0n,1n],[1n,0n]];
const rows=[[2n,-2n],[-2n,2n],[1n,1n]];
assert(test(rows,M)[0]>0n);checks++;
assert(rows.reduce((t,x)=>t+bil(x,M,x),0n)<0n);checks++;
eq(test([[1n,1n],[-1n,-1n]],M),q(0n,1n));checks++;
const R=[[2n,-1n,0n,2n,1n,1n,-1n],[-1n,2n,1n,0n,-1n,-2n,1n],[3n,0n,-1n,1n,2n,0n,2n]];
const quad=pairs=>{
  const A=R[0].map(()=>R[0].map(()=>0n));
  for(const [i,j,w] of pairs){A[i][j]=w;A[j][i]=w;}
  return A;
};
test(R,quad([[1,4,-1n],[2,3,-1n]]));
test(R,quad([[6,1,1n],[6,3,1n],[5,2,1n],[5,4,-1n]]));
console.log(checks+" exact native-product algebra checks");
