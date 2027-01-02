let tests=0;
function bits(x){let n=0;while(x){x&=x-1;n++;}return n;}
function put(i,T){if(T&(1<<i))return null;return [T|(1<<i),bits(T&((1<<i)-1))%2?-1:1];}
let max=0;
for(let d=1;d<=3;d++)for(let r=0;r<d;r++){
 const L=[],R=[];for(let i=0;i<(1<<d);i++){if(bits(i)===r)L.push(i);if(bits(i)===r+1)R.push(i);}
 const M=R.map(j=>L.map(i=>(i&j)===i?1:0));
 if(M.some(row=>row.reduce((a,b)=>a+b,0)!==r+1))throw Error('row');
 if(L.some((x,i)=>M.reduce((a,row)=>a+row[i],0)!==d-r))throw Error('col');
 if(M.length*(r+1)!==L.length*(d-r))throw Error('uniform singular vector');
 max=Math.max(max,(r+1)*(d-r));tests++;
}
if(max!==4)throw Error('B norm');
for(let T=0;T<64;T++)for(let a=0;a<3;a++){
 const u=put(2*a+1,T);const v=u?put(2*a,u[0]):null;
 if(((T>>(2*a))&3)===0){if(!v||v[0]!== (T|(3<<(2*a))) ||u[1]*v[1]!==1)throw Error('pair sign');}
 else if(v)throw Error('occupied pair');
 tests++;
}
for(let a=-6;a<=6;a++)for(let b=-6;b<=6;b++)for(let c=-6;c<=6;c++){
 const r=BigInt(a*a+b*b+c*c), D=1n+r, q0=1n-r, x=2n*BigInt(a),y=2n*BigInt(b),z=2n*BigInt(c), s=2n*(D-q0);
 if(q0*q0+x*x+y*y+z*z!==D*D)throw Error('unit');
 if(4n*(x*x+y*y+z*z)!==4n*s*D-s*s)throw Error('Pauli');
 tests++;
}
console.log("Exact checks",tests,"; B norm²=",max,"; centered norm=",2*Math.sqrt(max));