// Exact crossed D2 check for the 4^3 x 6 free-null bb fixture.
const Z=[0n,0n],mod=(n,d)=>((n%d)+d)%d;
const a=([r,s],[u,v])=>[r+u,s+v],m=([r,s],[u,v])=>[r*u-s*v,r*v+s*u];
const scale=([r,s],z)=>[r*z,s*z];
const powers=[[1n,0n],[0n,1n],[-1n,0n],[0n,-1n]];
const sin=j=>powers[mod(j,4)][1];
const c4=[2n,1n,0n,1n],c6=[4n,3n,1n,0n,1n,3n];
// B3 times 16; exact Gaussian integers on this grid.
function b([u,v,w,t]){
  return scale(m(m([0n,1n],a(powers[0],powers[mod(-w,4)])),
                 [sin(u)*c4[mod(v,4)],sin(v)*c4[mod(u,4)]]),c6[mod(t,6)]);
}
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
const lcm=(a,b)=>a*b/gcd(a,b);
const L=Array.from({length:16},(_,i)=>BigInt(i+1)).reduce(lcm,1n);
const eps=(i,j,k)=>BigInt((j-i)*(k-i)*(k-j)/2);
const sum=x=>x.reduce((a,b)=>a+b,0n);
for(let c=0;c<3;c++)for(let d=0;d<3;d++){
  const ia=[],ib=[];
  for(let x=0;x<3;x++)for(let y=0;y<3;y++){
    ia.push(eps(c,d,x)*eps(y,x,y));
    ib.push(eps(y,d,x)*eps(c,x,y));
  }
  if(sum(ia)!==0n||sum(ib)!==(c===d?2n:0n))throw Error("color");
}
function calc(h){
  let num=Z,count=0;
  for(let u=0;u<4;u++)for(let v=0;v<4;v++)for(let w=0;w<4;w++)for(let t=0;t<6;t++){
    const d=BigInt([u,v,w].reduce((r,k)=>r+[0,2,4,2][k],0)+[0,1,3,4,3,1][t]);
    if(!d)continue;
    const l=[u,v,w,t];
    num=a(num,scale(m(b(l),b(h.map((k,j)=>k-l[j]))), (v%2?-2n:2n)*L/d));
    count++;
  }
  if(count!==383)throw Error("mode count");
  return [num,384n*256n*L];
}
for(const [h,M,D,N,E] of [[[1,0,1,0],1403n,241920n,1403n,17418240n],
                          [[2,0,1,0],-11n,3780n,-11n,272160n]]){
  const [[re,im],den]=calc(h);
  if(re*D!==M*den||im*D!==-M*den)throw Error("convolution");
  const [xr,xi]=m([re,im],[-1n,1n]);
  if(xr!==0n||xi*E!==N*144n*den)throw Error("physical fixture");
  console.log(N.toString()+"i/"+E.toString()+" per color");
}
